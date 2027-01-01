import WLMI.Scaling.LayerPhase

/-! # Ordered depth first search as a sequence of token substitutions

Inputs are seeds (tag 0) interspersed with inert data from other
intervals. First visits emit an entry and an exit. A request for
a vertex no longer available has empty visible output.
-/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Flow

abbrev Tok (V : Type) := ℕ × V
variable {V : Type}
def ask (v : V) : Tok V := (0,v)
def enter (v : V) : Tok V := (1,v)
def leave (v : V) : Tok V := (2,v)
def skip (v : V) : Tok V := (3,v)
def edge (v : V) (d : ℕ) : Tok V := (4+d,v)

open Function Finset
variable [DecidableEq V]
  {G : V → List V} {S A B C D H L : Finset V}
  {p q u w y z : List (Tok V)}
  {i j k : V}

variable {e : Tok V}

def live (S : Finset V) (e : Tok V) := e.1 = 0 ∧ e.2 ∈ S
def seeds (S : Finset V) (x : List V) := (x.filter (· ∈ S)).map ask
def send (G : V → List V) (S : Finset V) (i : V) := seeds S (G i)
def frame (G : V → List V) (S : Finset V) (i : V) (p : List (Tok V)) :=
  enter i :: (send G S i ++ leave i :: p)

inductive Run (G : V → List V) (S : Finset V) :
    Finset V → List (Tok V) → List (Tok V) → Finset V → Prop
  | nil (A : Finset V) : Run G S A [] [] A
  | pass {A B : Finset V} {e : Tok V} {p q : List (Tok V)} (inactive : ¬live S e) (tail : Run G S A p q B) :
      Run G S A (e::p) (e::q) B
  | past {A B : Finset V} {v : V} {p q : List (Tok V)} (h : v ∈ S) (gone : v ∉ A) (tail : Run G S A p q B) :
      Run G S A (ask v :: p) q B
  | take {A B : Finset V} {v : V} {p q : List (Tok V)} (h : v ∈ S) (fresh : v ∈ A)
      (body : Run G S (A.erase v) (frame G S v p) q B) :
      Run G S A (ask v :: p) q B

namespace Run

theorem sub (h : Run G S A p q B) : B ⊆ A := by
  induction h with
  | nil => exact Subset.rfl
  | pass _ _ ih | past _ _ _ ih => exact ih
  | take _ _ _ ih => exact ih.trans (erase_subset ..)

theorem stop (h : Run G S A [] q B) : q = [] ∧ B = A := by cases h; exact ⟨rfl,rfl⟩

theorem join (h : Run G S A p q B) (k : Run G S B u w C) :
    Run G S A (p++u) (q++w) C := by
  induction h with
  | nil => exact k
  | pass e _ ih => exact .pass e (ih k)
  | past e z _ ih => exact .past e z (ih k)
  | take e z _ ih =>
    apply Run.take e z
    simpa only [frame,List.cons_append,List.append_assoc] using! ih k

theorem split (h : Run G S A (p++q) w C) :
    ∃ u y B, w = u++y ∧ Run G S A p u B ∧ Run G S B q y C := by
  generalize he : p++q = z at h
  induction h generalizing p with
  | nil => obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp he; exact ⟨[],[],_,rfl,.nil _,.nil _⟩
  | @pass A B e r x g t ih =>
    cases p with
    | nil => simp at he; subst q; exact ⟨[],_,_,rfl,.nil _,.pass g t⟩
    | cons i p =>
      rw [List.cons_append] at he
      obtain ⟨rfl,hl⟩ := List.cons.inj he
      obtain ⟨u,y,D,rfl,h,k⟩ := ih hl
      exact ⟨i::u,y,D,rfl,.pass g h,k⟩
  | @past A B i r x g e t ih =>
    cases p with
    | nil => simp at he; subst q; exact ⟨[],_,_,rfl,.nil _,.past g e t⟩
    | cons j p =>
      rw [List.cons_append] at he
      obtain ⟨rfl,hl⟩ := List.cons.inj he
      obtain ⟨u,y,D,rfl,h,k⟩ := ih hl
      exact ⟨u,y,D,rfl,.past g e h,k⟩
  | @take A B i r x g e t ih =>
    cases p with
    | nil => simp at he; subst q; exact ⟨[],_,_,rfl,.nil _,.take g e t⟩
    | cons j p =>
      rw [List.cons_append] at he
      obtain ⟨rfl,hl⟩ := List.cons.inj he
      have f : frame G S i p ++ q = frame G S i r := by
        simp only [frame,List.cons_append,List.append_assoc,hl]
      obtain ⟨u,y,D,rfl,h,k⟩ := ih f
      exact ⟨u,y,D,rfl,.take g e h,k⟩

theorem passive (h : Run G S A (e::p) q B) (he : ¬live S e) :
    ∃ u, q = e::u ∧ Run G S A p u B := by
  cases h with
  | pass _ h => exact ⟨_,rfl,h⟩
  | past g _ _ | take g _ _ => exact (he ⟨rfl,g⟩).elim

theorem used (h : Run G S A (ask i :: p) q B) (hi : i ∈ S) : i ∉ B := by
  cases h with
  | pass g _ => exact (g ⟨rfl,hi⟩).elim
  | past _ e t => exact fun g => e (t.sub g)
  | take _ _ t => exact fun g => notMem_erase _ _ (t.sub g)

end Run
end WLMI.Flow
end

/-! # Crossing between two intervals on an exit event -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Flow
open Function Finset
variable {V : Type} [DecidableEq V]
  {G : V → List V} {S A B C D H L : Finset V}
  {p q u w y z : List (Tok V)}
  {i j k : V}

structure Divide (G : V → List V) (H L : Finset V) : Prop where
  apart : Disjoint H L
  upper : ∀ i ∈ H, send G (H ∪ L) i = send G H i ++ send G L i
  lower : ∀ i ∈ L, send G (H ∪ L) i = send G L i

def release (G : V → List V) (H L : Finset V) (e : Tok V) :=
  if e.1=2 ∧ e.2 ∈ H then send G L e.2 ++ [e] else [e]
def expand (G : V → List V) (H L : Finset V) (p : List (Tok V)) :=
  p.flatMap (release G H L)

theorem mem_send {e : Tok V} (he : e ∈ send G S i) :
    e.1 = 0 ∧ e.2 ∈ S ∧ e.2 ∈ G i := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
  have hg := List.mem_filter.mp hi
  exact ⟨rfl,of_decide_eq_true hg.2,hg.1⟩

theorem expand_same (h : ∀ e ∈ p, e.1 = 2 → e.2 ∉ H) :
    expand G H L p = p := by
  induction p with
  | nil => rfl
  | cons e p ih =>
    have hf : ¬ (e.1=2 ∧ e.2 ∈ H) := fun k => h e (by simp) k.1 k.2
    rw [expand,List.flatMap_cons,release,ite_eq_right hf]
    exact congrArg (e :: ·) (ih fun _ a => h _ (List.mem_cons_of_mem _ a))

theorem Divide.replace (h : Divide G H L) (hi : i ∈ H) :
    expand G H L (frame G H i p) = frame G (H∪L) i (expand G H L p) := by
  have hs : expand G H L (send G H i) = send G H i := expand_same (by
    intro e he hh
    have := (mem_send he).1; omega)
  unfold expand at hs
  simp only [expand,frame,List.flatMap_cons,List.flatMap_append,hs,h.upper i hi]
  simp [release,enter,leave,hi]

def Quiet (H : Finset V) (p : List (Tok V)) := ∀ e ∈ p, ¬ live H e

theorem release_quiet {e : Tok V} (h : Divide G H L) (he : ¬ live H e) :
    Quiet H (release G H L e) := by
  unfold release; split
  · intro v hv
    rcases List.mem_append.mp hv with hv|hv
    · exact fun g => disjoint_left.mp h.apart g.2 (mem_send hv).2.1
    · obtain rfl := List.mem_singleton.mp hv; exact he
  · intro v hv; obtain rfl := List.mem_singleton.mp hv; exact he

theorem Run.embed (h : Run G L A p q B) (f : Divide G H L) (hc : C ⊆ H) (hs : Quiet H p) :
    Run G (H∪L) (C∪A) p q (C∪B) := by
  induction h with
  | nil => exact .nil _
  | pass hv _ ih =>
    exact .pass (fun z => (mem_union.mp z.2).elim
      (fun e => hs _ List.mem_cons_self ⟨z.1,e⟩) (fun e => hv ⟨z.1,e⟩))
      (ih fun _ g => hs _ (List.mem_cons_of_mem _ g))
  | past h g _ ih =>
    apply Run.past (mem_union_right _ h)
    · exact fun u => (mem_union.mp u).elim (fun x => disjoint_left.mp f.apart (hc x) h) g
    · exact ih fun _ e => hs _ (List.mem_cons_of_mem _ e)
  | @take A B v p q hv hg _ ih =>
    apply Run.take (mem_union_right _ hv) (mem_union_right _ hg)
    have he : (C ∪ A).erase v = C ∪ A.erase v := by
      have hn : v ∉ C := fun w => disjoint_left.mp f.apart (hc w) hv
      ext i; by_cases e : i = v <;> simp [e,hn]
    rw [he,frame,f.lower v hv]
    apply ih
    intro e hg
    simp only [frame,List.mem_cons,List.mem_append] at hg
    rcases hg with rfl|g|rfl|g
    · simp [live,enter]
    · exact fun a => disjoint_left.mp f.apart a.2 (mem_send g).2.1
    · simp [live,leave]
    · exact hs e (List.mem_cons_of_mem _ g)

theorem Run.cascade (h : Run G H A p q B) (f : Divide G H L)
    (ha : A ⊆ H) (hc : C ⊆ L)
    (g : Run G L C (expand G H L q) z D) :
    Run G (H∪L) (A∪C) (expand G H L p) z (B∪D) := by
  induction h generalizing C z with
  | nil =>
    obtain ⟨rfl,rfl⟩ := g.stop
    exact Run.nil _
  | pass he _ ih =>
    rw [expand,List.flatMap_cons] at g ⊢
    obtain ⟨u,y,E,rfl,s,t⟩ := g.split
    exact (s.embed f ha (release_quiet f he)).join (ih ha (s.sub.trans hc) t)
  | @past A B i p q hi hu _ ih =>
    have r := ih ha hc g
    rw [expand,List.flatMap_cons,show release G H L (ask i) = [ask i] from rfl]
    exact Run.past (mem_union_left _ hi)
      (fun e => (mem_union.mp e).elim hu (fun h => disjoint_left.mp f.apart hi (hc h))) r
  | @take A B i p q hi hu _ ih =>
    have r := ih ((erase_subset ..).trans ha) hc g
    rw [f.replace hi] at r
    have he : (A∪C).erase i = A.erase i ∪ C := by
      have hn : i ∉ C := fun w => disjoint_left.mp f.apart hi (hc w)
      ext j; by_cases e : j = i <;> simp [e,hn]
    rw [expand,List.flatMap_cons,show release G H L (ask i) = [ask i] from rfl]
    exact Run.take (mem_union_left _ hi) (mem_union_left _ hu) (he.symm ▸ r)

theorem Run.merge (h : Run G H A p q B) (f : Divide G H L)
    (ha : A ⊆ H) (hc : C ⊆ L) (clean : ∀ e ∈ p, e.1 = 2 → e.2 ∉ H)
    (g : Run G L C (expand G H L q) z D) :
    Run G (H∪L) (A∪C) p z (B∪D) := by
  have h := h.cascade f ha hc g
  rwa [expand_same clean] at h

end WLMI.Flow
end

/-! # Deleting repeated requests at one split and during a local enumeration -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Flow
open Function Finset
variable {V : Type} [DecidableEq V]
  {G : V → List V} {S A B C D H L : Finset V}
  {p q u w y z : List (Tok V)}
  {i j k : V}

inductive Trim (S : Finset V) :
    Finset V → List (Tok V) → List (Tok V) → Finset V → Prop
  | nil (A : Finset V) : Trim S A [] [] A
  | pass {A B : Finset V} {e : Tok V} {p q : List (Tok V)} (h : Trim S A p q B) :
      Trim S A (e :: p) (e :: q) B
  | emit {A B : Finset V} {v : V} {p q : List (Tok V)} (hi : v ∈ S)
      (h : Trim S (A.erase v) p q B) : Trim S A (ask v :: p) (ask v :: q) B
  | omitReq {A B : Finset V} {v : V} {p q : List (Tok V)} (hi : v ∈ S) (hv : v ∉ A)
      (h : Trim S A p q B) : Trim S A (ask v :: p) q B

def front (G : V → List V) (S A : Finset V) (i : V) := (send G S i).find? fun e => e.2 ∈ A

theorem Trim.find {A : Finset V} (hp : ∀ e ∈ p, e.1 = 0 ∧ e.2 ∈ S)
    {e : Tok V} (he : p.find? (fun e => e.2 ∈ A) = some e) :
    ∃ y, p = (p.takeWhile fun e => e.2 ∉ A) ++ e::y ∧
      Trim S A (p.takeWhile fun e => e.2 ∉ A) [] A := by
  induction p with
  | nil => simp at he
  | cons u p ih =>
    obtain ⟨hz,hs⟩ := hp u List.mem_cons_self
    by_cases h : u.2 ∈ A
    · simp [h] at he
      subst e; exact ⟨p,by simp [h],by simp [h,Trim.nil]⟩
    · simp [h] at he
      obtain ⟨y,hy,t⟩ := ih (fun _ e => hp _ (List.mem_cons_of_mem _ e)) he
      refine ⟨y,by simpa [h] using hy,?_⟩
      rw [List.takeWhile_cons,ite_eq_left (by simp [h])]
      exact (show ask u.2 = u by exact Prod.ext hz.symm rfl) ▸ Trim.omitReq hs h t

end WLMI.Flow
end

/-! # Reading the next unvisited neighbor without materializing an adjacency list -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Flow
open Function Finset
variable {V : Type} [DecidableEq V]
  {G : V → List V} {S A B C D H L : Finset V}
  {p q u w y z : List (Tok V)}
  {i j k : V}

def Probe (S : Finset V) (p : List (Tok V)) := ∀ e ∈ p, e.1 = 0 ∧ e.2 ∈ S
def Spare (A : Finset V) (p : List (Tok V)) := ∀ e ∈ p, e.2 ∉ A

theorem probing (G : V → List V) (S : Finset V) (i : V) : Probe S (send G S i) :=
  fun _ he => ⟨(mem_send he).1,(mem_send he).2.1⟩

theorem Spare.down (h : Spare A p) (s : C ⊆ A) : Spare C p :=
  fun e he u => h e he (s u)

theorem Run.past_iff (h : i ∈ S) (g : i ∉ A) :
    Run G S A (ask i :: p) q B ↔ Run G S A p q B := by
  refine ⟨fun f => ?_,.past h g⟩
  cases f with
  | pass t _ => exact (t ⟨rfl,h⟩).elim
  | take _ e _ => exact (g e).elim
  | past _ _ t => exact t

theorem Run.remove (h : Spare A p) (s : Probe S p) :
    Run G S A (p++u) q B ↔ Run G S A u q B := by
  induction p with
  | nil => exact Iff.rfl
  | cons e p ih =>
    have g := s e List.mem_cons_self
    rw [List.cons_append]
    apply Iff.trans _ (ih (fun _ hu => h _ (List.mem_cons_of_mem _ hu))
      (fun _ hu => s _ (List.mem_cons_of_mem _ hu)))
    exact (show ask e.2 = e from Prod.ext g.1.symm rfl) ▸
      Run.past_iff g.2 (h _ List.mem_cons_self)

theorem front_none (h : front G S A i = none) : Spare A (send G S i) := by
  intro e he
  have t := List.find?_eq_none.mp h e he
  simpa using t

theorem spare_prefix (A : Finset V) (p : List (Tok V)) :
    Spare A (p.takeWhile fun e => e.2 ∉ A) := by
  induction p with
  | nil => intro e he; contradiction
  | cons e p ih =>
    rw [List.takeWhile_cons]
    split
    · next h =>
      intro v hv
      rcases List.mem_cons.mp hv with rfl|g
      · exact of_decide_eq_true h
      · exact ih v g
    · intro v hv; contradiction

theorem front_some (h : front G S A i = some (ask j)) :
    ∃ u v, send G S i = u ++ ask j :: v ∧ Probe S u ∧ Spare A u ∧ j ∈ S ∧ j ∈ A := by
  obtain ⟨v,hv,-⟩ := Trim.find (probing G S i) h
  refine ⟨_,v,hv,?_,?_,?_,?_⟩
  · exact fun _ e => probing G S i _ ((List.takeWhile_prefix _).subset e)
  · exact spare_prefix A (send G S i)
  · exact (mem_send (List.mem_of_find?_eq_some h)).2.1
  · have hh := List.find?_some h
    exact of_decide_eq_true hh

theorem Run.lookup (h : front G S D i = some (ask j)) (ha : A ⊆ D) :
    Run G S A (send G S i ++ p) q B ↔ Run G S A (ask j :: (send G S i ++ p)) q B := by
  obtain ⟨u,v,he,hu,hz,hj,_⟩ := front_some h
  have hz := hz.down ha
  rw [he,List.append_assoc,List.cons_append,Run.remove hz hu]
  let d := v ++ p
  constructor
  · intro k
    obtain ⟨x,y,D,rfl,f,g⟩ := Run.split (p:=[ask j]) (q:=d) k
    have k' := (Run.remove (hz.down f.sub) hu).mpr ((Run.past_iff hj (f.used hj)).mpr g)
    exact f.join k'
  · intro k
    obtain ⟨x,y,D,rfl,f,g⟩ := Run.split (p:=[ask j]) (q:=u ++ ask j :: d) k
    exact f.join ((Run.past_iff hj (f.used hj)).mp ((Run.remove (hz.down f.sub) hu).mp g))

end WLMI.Flow
end

/-! # Volumes of prefixes and barriers in pipelined search -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Flow
open Function Finset
variable {V : Type} [DecidableEq V]
  {G : V → List V} {S A B C D H L : Finset V}
  {p q u w y z : List (Tok V)}
  {i j k : V}

  {h b d t : ℕ} {e : Tok V}
open List

def localAt (S : Finset V) (e : Tok V) : Prop := e.1 < 4 ∧ e.2 ∈ S
instance : Decidable (localAt S e) := by unfold localAt; infer_instance

def took (S : Finset V) (p : List (Tok V)) := p.filter (fun e => localAt S e)
def vol (S : Finset V) (p : List (Tok V)) := (took S p).length
def bar (h : ℕ) (p : List (Tok V)) := (p.filter (fun e => 5+h ≤ e.1)).length
def prior (h : ℕ) (p : List (Tok V)) := bar h p.dropLast

@[simp] theorem took_nil : took S [] = [] := rfl
@[simp] theorem vol_nil : vol S [] = 0 := rfl
@[simp] theorem bar_nil : bar (V:=V) h [] = 0 := rfl
@[simp] theorem prior_nil : prior (V:=V) h [] = 0 := rfl

theorem took_cons : took S (e::p) = if localAt S e then e::took S p else took S p := by
  simp [took,List.filter_cons]
theorem vol_cons : vol S (e::p) = (if localAt S e then 1 else 0) + vol S p := by
  rw [vol,took_cons]; split <;> simp [vol,add_comm]
theorem bar_cons : bar h (e::p) = (if 5+h ≤ e.1 then 1 else 0) + bar h p := by
  simp only [bar,List.filter_cons,decide_eq_true_eq]; split <;> simp [add_comm]
@[simp] theorem took_append : took S (p++q) = took S p ++ took S q := List.filter_append _ _
@[simp] theorem vol_append : vol S (p++q) = vol S p + vol S q := by simp [vol]
@[simp] theorem bar_append : bar h (p++q) = bar h p + bar h q := by simp [bar]

theorem prior_cons (k : p ≠ []) : prior h (e::p) =
    (if 5+h ≤ e.1 then 1 else 0) + prior h p := by
  rw [prior,dropLast_cons_of_ne_nil k,bar_cons]; rfl

theorem prior_append (k : q ≠ []) : prior h (p++q) = bar h p + prior h q := by
  rw [prior,dropLast_append_of_ne_nil k,bar_append]; rfl

theorem prior_le (h : ℕ) (p : List (Tok V)) : prior h p ≤ bar h p := by
  induction p with
  | nil => exact le_rfl
  | cons e p ih =>
    by_cases hp : p = []
    · subst p; exact Nat.zero_le _
    rw [prior_cons hp,bar_cons]
    exact Nat.add_le_add_left ih _

theorem bar_le (h : ℕ) (p : List (Tok V)) : bar h p ≤ prior h p + 1 := by
  induction p with
  | nil => simp
  | cons e p ih =>
    by_cases hp : p = []
    · subst p; rw [bar_cons,bar_nil]; split <;> omega
    rw [prior_cons hp,bar_cons]; omega

theorem vol_mono (s : A ⊆ S) (p : List (Tok V)) : vol A p ≤ vol S p := by
  induction p with
  | nil => exact le_rfl
  | cons e p ih =>
    have k : localAt A e → localAt S e := fun a => ⟨a.1,s a.2⟩
    rw [vol_cons,vol_cons]; split_ifs <;> first | omega | solve_by_elim

theorem vol_add (s : Disjoint H L) (p : List (Tok V)) :
    vol (H∪L) p = vol H p + vol L p := by
  induction p with
  | nil => rfl
  | cons e p ih =>
    have k : ¬ (e.2 ∈ H ∧ e.2 ∈ L) := fun a => disjoint_left.mp s a.1 a.2
    simp only [vol_cons,localAt,mem_union,ih]
    by_cases ha : e.1 < 4 <;> by_cases hh : e.2 ∈ H <;> by_cases hl : e.2 ∈ L <;>
      simp [ha,hh,hl] at k ⊢ <;> omega

theorem vol_pre (S : Finset V) (k : p <+: q) : vol S p ≤ vol S q :=
  (k.filter _).length_le

theorem bar_pre (h : ℕ) (k : p <+: q) : bar h p ≤ bar h q :=
  (k.filter _).length_le

theorem vol_drop (S : Finset V) (p : List (Tok V)) : vol S p ≤ vol S p.dropLast + 1 := by
  induction p with
  | nil => simp
  | cons e p ih =>
    by_cases hp : p = []
    · subst p; rw [vol_cons,vol_nil]; split <;> omega
    rw [dropLast_cons_of_ne_nil hp,vol_cons,vol_cons]; omega

theorem vol_diff (s : A ⊆ S) (k : p <+: q) : vol A q + vol S p ≤ vol A p + vol S q := by
  obtain ⟨u,rfl⟩ := k
  rw [vol_append,vol_append]; have := vol_mono s u; omega

def Ahead (h : ℕ) (p q : List (Tok V)) :=
  ∀ d ≥ h, prior d p ≤ prior d q
theorem Ahead.refl (h : ℕ) (p : List (Tok V)) : Ahead h p p := fun _ _ => le_rfl
theorem Ahead.trans (a : Ahead h p q) (k : Ahead h q u) : Ahead h p u :=
  fun d hd => (a d hd).trans (k d hd)
theorem Ahead.weaken (a : Ahead h p q) (k : h ≤ d) : Ahead d p q :=
  fun _ hd => a _ (k.trans hd)
theorem Ahead.bound (a : Ahead h p q) (k : h ≤ d) : bar d p ≤ bar d q + 1 :=
  (bar_le d p).trans (Nat.add_le_add_right ((a d k).trans (prior_le d q)) _)

structure Puff (h : ℕ) (p q : List (Tok V)) : Prop where
  length : p.length ≤ q.length
  full : ∀ S, vol S p ≤ vol S q
  cut : ∀ y, y <+: q → ∃ x, x <+: p ∧ (∀ d ≥ h, bar d x = bar d y) ∧
    ∀ S, vol S x ≤ vol S y

theorem Puff.refl (h : ℕ) (p : List (Tok V)) : Puff h p p :=
  ⟨le_rfl,fun _ => le_rfl,fun x k => ⟨x,k,fun _ _ => rfl,fun _ => le_rfl⟩⟩
theorem Puff.trans (a : Puff h p q) (k : Puff h q u) : Puff h p u := by
  refine ⟨a.length.trans k.length,fun S => (a.full S).trans (k.full S),fun y f => ?_⟩
  obtain ⟨w,hw,gw,lw⟩ := k.cut y f
  obtain ⟨z,hz,gz,lz⟩ := a.cut w hw
  exact ⟨z,hz,fun d hd => (gz d hd).trans (gw d hd),fun S => (lz S).trans (lw S)⟩
theorem Puff.weaken (a : Puff h p q) (k : h ≤ d) : Puff d p q := by
  refine ⟨a.length,a.full,fun y f => ?_⟩
  obtain ⟨z,hz,gz,lz⟩ := a.cut y f
  exact ⟨z,hz,fun _ hd => gz _ (k.trans hd),lz⟩

end WLMI.Flow
end
