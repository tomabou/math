import WLMI.Language.StackCost
import WLMI.Scaling.LayerPhase
import WLMI.Algebra.NormalizeBound

/-! # Compile a canonical priority choice to a scan -/
noncomputable section
namespace WLMI.Layer
open Function
variable {K : Type} [Field K] {r n : ℕ} {D F : Tab K r n} {S : Pair K r n}
  {x y : Wt r} {a b : Height r} {c : Height n} {p q : Wt n}
  {i j u v : Fin r} {e f : Fin n} {T : ℕ}

open Model Model.Build
variable [DecidableEq K] {X : Type} {m d k t : ℕ}

def prefer (h : Height m) (i j : Fin m) : Bool :=
  if h i = h j then decide (i ≤ j) else decide (h i ≤ h j)

theorem prefer_iff {h : Height m} {i j : Fin m} :
    prefer h i j = true ↔ priority h i ≤ priority h j := by
  rw [priority,priority,Prod.Lex.le_iff]
  simp only [prefer]
  split <;> simp_all; omega

def offer (h : Height m) (P : Fin m → Prop) [DecidablePred P]
    (i : Fin m) (u : Option (Fin m)) :=
  if P i then if prefer h i (u.getD i) then Option.some (u.getD i) else Option.some i else u

theorem first_fold (h : Height m) (P : Fin m → Prop) [DecidablePred P] :
    (List.finRange m).foldr (offer h P) none = first h P := by
  have hs (l : List (Fin m)) :
      match l.foldr (offer h P) none with
      | none => ∀ j ∈ l, ¬ P j
      | Option.some j => P j ∧ ∀ i ∈ l, P i → priority h i ≤ priority h j := by
    induction l with
    | nil => simp
    | cons i l ih =>
      simp only [List.foldr_cons,offer]
      cases he : l.foldr (offer h P) none with
      | none =>
        rw [he] at ih
        by_cases hi : P i
        · simp only [hi,ite_true,Option.getD_none,prefer_iff,le_refl]
          exact ⟨trivial,fun j hj hp => (List.mem_cons.mp hj).elim
            (fun h => le_of_eq (by rw [h])) (fun hm => False.elim (ih j hm hp))⟩
        · exact (by simpa [hi] using ih)
      | some j =>
        rw [he] at ih
        obtain ⟨hj,hp⟩ := ih
        simp only [Option.getD_some,prefer_iff]
        by_cases hi : P i
        · simp only [hi,ite_true]
          by_cases hle : priority h i ≤ priority h j
          · rw [ite_eq_left hle]
            exact ⟨hj,fun u hu g => (List.mem_cons.mp hu).elim (fun e => e.symm ▸ hle)
              (fun hl => hp u hl g)⟩
          · rw [ite_eq_right hle]
            exact ⟨hi,fun u hu g => (List.mem_cons.mp hu).elim (fun e => by rw [e])
              (fun hl => (hp u hl g).trans (le_of_not_ge hle))⟩
        · simp only [ite_eq_right hi]
          exact ⟨hj,fun u hu g => hp u ((List.mem_cons.mp hu).resolve_left
            (fun e => hi (e ▸ g))) g⟩
  specialize hs (List.finRange m)
  cases he : (List.finRange m).foldr (offer h P) none <;> rw [he] at hs
  · cases hg : first h P with
    | none => rfl
    | some j => exact False.elim (hs j (List.mem_finRange _) (first_some hg).1)
  · rename_i i
    cases hg : first h P with
    | none => exact False.elim (first_none hg i hs.1)
    | some j =>
      have ha := le_antisymm ((first_some hg).2 i hs.1)
        (hs.2 j (List.mem_finRange _) (first_some hg).1)
      exact congrArg Option.some (congrArg (fun v : Lex (ℕ × Fin m) => (ofLex v).2) ha)

abbrev SelectIn (m : ℕ) := Height m × Fin m × Fin m

def preferCode : Build K (fun x : SelectIn m => prefer x.1 x.2.1 x.2.2) 100 := by
  apply Build.limit
  · unfold prefer
    apply Build.cond
    · scalar
    · exact (pair (proj₁ (atom .snd)) (proj₂ (atom .snd))).seq (atom .fle)
    · apply natLE <;> scalar
  · decide

def firstCode {h : X → Height m} (P : X → Fin m → Prop)
    [D : ∀ x, DecidablePred (P x)] (ph : Build K h t)
    (p : Build K (fun z : X × Fin m => decide (P z.1 z.2)) k) :
    Build K (fun x => first (h x) (P x)) (3+m*(t+k+180)) := by
  apply Build.limit
  · apply equal (f := fun x => (List.finRange m).foldr (offer (h x) (P x)) none)
    · apply Build.fold (g := fun x => offer (h x) (P x))
      · scalar
      · unfold offer
        apply Build.cond
        · exact ((pair (atom .fst) (proj₁ (atom .snd))).seq p)
        · apply branch
          · exact ((pair ((atom .fst).seq ph)
              (pair (proj₁ (atom .snd)) (getD (proj₂ (atom .snd)) (proj₁ (atom .snd))))).seq
                preferCode)
          · scalar
          · scalar
        · scalar
    · intro x; exact first_fold _ _
  · norm_num; ring_nf; omega

variable {f g : X → Prop} [DecidablePred f] [DecidablePred g]
def both (p : Build K (fun x => decide (f x)) t) (q : Build K (fun x => decide (g x)) k) :
    Build K (fun x => decide (f x ∧ g x)) (t+1+max k 2) := by
  apply (branch p q (atom .no)).equal
  intro x; by_cases h : f x <;> simp [h]

def deny (p : Build K (fun x => decide (f x)) t) :
    Build K (fun x => decide (¬f x)) (t+1+max 2 2) := by
  apply (branch p (atom .no) (atom .yes)).equal
  intro x; by_cases h : f x <;> simp [h]

end WLMI.Layer
end

/-! # Stack record for an exchanged column and its two row indices -/
noncomputable section
namespace WLMI.Layer

abbrev Triple (r n : ℕ) := Fin r × Fin r × Fin n

end WLMI.Layer
end

/-! # Separate the decision to unwind from its variable cost -/
noncomputable section
namespace WLMI.Layer
open Function
variable {K : Type} [Field K] {r n : ℕ} {D F : Tab K r n} {S : Pair K r n}
  {x y : Wt r} {a b : Height r} {c : Height n} {p q : Wt n}
  {i j u v : Fin r} {e f : Fin n} {T : ℕ}

open Model Model.Build
variable [DecidableEq K] {X : Type} {m d k t : ℕ}

abbrev Outcome (K : Type) (r n : ℕ) := Work K r n ⊕ Frame K r n

def resumeCode : Build K (@resumeAt r n) 20 := by
  apply Build.limit
  · apply ((atom (K := K) (.pop (X := Triple r n))).mapO
      (g := fun _ y => (y.1.1,y.2)) (by scalar)).equal
    intro l; cases l <;> rfl
  · decide

end WLMI.Layer
end

/-! # Empty matching at a dual majorant, including the all-zero digit -/
noncomputable section
namespace WLMI.Layer
open Function
variable {K : Type} [Field K] {r n : ℕ} {D F : Tab K r n} {S : Pair K r n}
  {x y : Wt r} {a b : Height r} {c : Height n} {p q : Wt n}
  {i j u v : Fin r} {e f : Fin n} {T : ℕ}

open Finset
variable {w z : Wt n} {s : Finset (Fin n)} {A B : Tab K r n} {U : ℕ}

def blank (A B : Tab K r n) (x y : Wt r) (z : Wt n) : Config K r n :=
  ((((A,vacant r n),(B,vacant r n)),(x,y),
    (fun _ => floor r n+1),(fun _ => floor r n+1),(fun _ => floor r n)),z)

theorem blank_ordered (ha : Represents D A) (hb : Represents F B)
    (hx : Grid x) (hy : Grid y) (hz : Grid z) (hm : Majorant A B w x y z) :
    Ordered D F w (blank A B x y z) := by
  refine ⟨⟨⟨ha,hb,?_,?_,rfl⟩,?_,?_⟩,hx,hy,hz⟩
  · intro i e h; cases h
  · intro i e h; cases h
  · change Good ((A,vacant r n),(B,vacant r n)) x y
      (fun _ => floor r n+1) (fun _ => floor r n+1) (fun _ => floor r n)
      z (dualR w z) (top r n)
    refine ⟨fun h => hm.left _ _ h,?_,fun _ => Nat.lt_succ_self _,?_,
      fun _ => Nat.succ_pos _,fun _ => by unfold top; omega,?_⟩
    · intro j e h
      unfold dualR
      linarith [hm.right j e h]
    · intro j e h
      have he : y j = w e - z e - 1 := h.2
      linarith [hm.right j e h.1]
    · intro i j e h; cases h.1
  · change Blocked ((A,vacant r n),(B,vacant r n)) (weight z (dualR w z)) x y
    rw [dualR_weight]
    refine ⟨fun _ => True,fun _ => False,fun _ _ => trivial,fun _ _ => id,
      fun _ _ _ _ _ => trivial,?_⟩
    intro i j e h he _
    linarith [hm.left i e h.1,hm.right j e h.2]

theorem blank_budget (ha : Represents D A) (hb : Represents F B) (hw : Grid w)
    (hx : Grid x) (hy : Grid y) (hz : Grid z) (hm : Majorant A B w x y z)
    (hs : Basis D F s) (hu : value x y - wt w s + r ≤ (U:ℝ)) :
    Budget D F w z (blank A B x y z) s U := by
  obtain ⟨hc,he⟩ := basis_iff.mp hs
  refine ⟨blank_ordered ha hb hx hy hz hm,hw,hc,he,hm,?_⟩
  intro t _ _
  apply le_trans _ hu
  apply add_le_add_right
  exact_mod_cast (card_le_card (sdiff_subset (t := t) (s := s))).trans_eq he

def origin (D F : Tab K r n) : Config K r n := blank D F 0 0 0

theorem origin_budget (hs : Basis D F s) :
    Budget D F 0 0 (origin D F) s (5*r) := by
  apply blank_budget (fun _ _ _ _ => Iff.rfl) (fun _ _ _ _ => Iff.rfl)
    (fun _ => whole_zero) (fun _ => whole_zero) (fun _ => whole_zero)
    (fun _ => whole_zero) _ hs
  · simp [value,score,wt]; linarith
  · exact ⟨fun _ _ _ => le_rfl,fun _ _ _ => by simp⟩
end WLMI.Layer
end

/-! # Doubling prices, then renormalizing only the second matrix -/
noncomputable section
namespace WLMI.Layer
open Function
variable {K : Type} [Field K] {r n : ℕ} {D F : Tab K r n} {S : Pair K r n}
  {x y : Wt r} {a b : Height r} {c : Height n} {p q : Wt n}
  {i j u v : Fin r} {e f : Fin n} {T : ℕ}

open Finset
variable {w z : Wt n} {s : Finset (Fin n)} {v : Config K r n}

structure Next (w z : Wt n) : Prop where
  integral : Grid z
  lo : ∀ e, w e + w e - 1 ≤ z e
  hi : ∀ e, z e ≤ w e + w e + 1

def double {m : ℕ} (u : Wt m) := fun i => u i + u i
def complement (z : Wt n) (p : Wt n) := fun e => z e - double p e

theorem Next.sum (h : Next w z) (s : Finset (Fin n)) :
    wt w s + wt w s - (s.card:ℝ) ≤ wt z s := by
  have hh := sum_le_sum (s := s) (fun i _ => h.lo i)
  simpa [wt,sum_sub_distrib,sum_add_distrib] using hh

theorem Next.upper (h : Next w z) (ho : Ordered D F w v)
    {j : Fin r} {e : Fin n} (he : v.tab.2.1 j e ≠ 0) :
    complement z v.2 e ≤ double v.Y j + 3 := by
  have hy : w e - v.2 e - 1 ≤ v.Y j := ho.closed.good.r he
  unfold complement double
  linarith [h.hi e]

theorem Next.gap (h : Next w z) (ho : Ordered D F w v) (hv : defect v.tab = 0)
    {Y : Tab K r n × Wt r}
    (hn : Normalize.Normal v.tab.2.1 (complement z v.2) Y) :
    value (double v.X) Y.2 - wt z (picked v.tab.1.2) + r ≤ ((5*r:ℕ):ℝ) := by
  have h₁ := hn.upper (fun j => double v.Y j + 3) (fun _ _ g => h.upper ho g)
  have h₂ : score Y.2 ≤ score v.Y + score v.Y + (r:ℝ)*3 := by
    simpa [score,double,sum_add_distrib] using h₁
  have h₃ := h.sum (picked v.tab.1.2)
  have he := full_eq ho.closed.valid ho.feasible rfl hv
  rw [(basis_iff.mp (ho.opt hv).1).2] at h₃
  have hd : score (double v.X) = score v.X + score v.X := by
    simp [score,double,sum_add_distrib]
  rw [value,hd]
  unfold value at he
  push_cast
  linarith

variable [DecidableEq K] {b : ℕ} (N : Normalize.Builder K r n b)

def beginDigit (z : Wt n) (v : Config K r n) :=
  let Y := N.out v.tab.2.1 (complement z v.2)
  blank v.tab.1.1 Y.1 (double v.X) Y.2 (double v.2)

theorem begin_budget (h : Next w z) (ho : Ordered D F w v) (hv : defect v.tab = 0) :
    Budget D F z (double v.2) (beginDigit N z v) (picked v.tab.1.2) (5*r) := by
  let hs := (ho.opt hv).1
  obtain ⟨hc,he⟩ := basis_iff.mp hs
  have ha : Valid D F v.tab := ho.closed.valid
  have hn := N.spec v.tab.2.1 (complement z v.2) _ (ha.transport hc).2 he
  have hp : Grid (double v.2) := fun i => (ho.gp i).add (ho.gp i)
  refine blank_budget ha.left (Normalize.trans ha.right hn.rep) h.integral
    (fun i => (ho.gx i).add (ho.gx i)) ?_ hp ⟨?_,hn.major⟩ hs (h.gap ho hv hn)
  · obtain ⟨u,_,_,hu⟩ := hn.realize
    intro j
    rw [hu]
    exact (h.integral _).sub (hp _)
  · intro i e g
    exact add_le_add (ho.closed.good.l g) (ho.closed.good.l g)

end WLMI.Layer
end

/-! # Restoring the order with rank counts against r row priorities -/
noncomputable section
namespace WLMI.Layer
open Function
variable {K : Type} [Field K] {r n : ℕ} {D F : Tab K r n} {S : Pair K r n}
  {x y : Wt r} {a b : Height r} {c : Height n} {p q : Wt n}
  {i j u v : Fin r} {e f : Fin n} {T : ℕ}

open Model Model.Build
variable [DecidableEq K] {X : Type} {m d k t : ℕ}
open Finset

def prevTest : Build K (fun z : Priority × Priority => decide (z.1 < z.2)) 60 := by
  let u : Build K (fun z : Priority × Priority => (ofLex z.1).1) 4 :=
    proj₁ (atom (K := K) (.fst (X := ℝ × ℕ) (Y := ℝ × ℕ)))
  let v : Build K (fun z : Priority × Priority => (ofLex z.2).1) 4 :=
    proj₁ (atom (K := K) (.snd (X := ℝ × ℕ) (Y := ℝ × ℕ)))
  let a := (u.pair v).seq (atom .lt)
  let b := (v.pair u).seq (atom .lt)
  let p : Build K (fun z : Priority × Priority => (ofLex z.1).2) 4 :=
    proj₂ (atom (K := K) (.fst (X := ℝ × ℕ) (Y := ℝ × ℕ)))
  let q : Build K (fun z : Priority × Priority => (ofLex z.2).2) 4 :=
    proj₂ (atom (K := K) (.snd (X := ℝ × ℕ) (Y := ℝ × ℕ)))
  let c := deny (natLE q p)
  apply Build.limit
  · apply (branch a (atom .yes) (branch b (atom .no) c)).equal
    intro z
    simp only [Prod.Lex.lt_iff,not_le]
    rcases lt_trichotomy (ofLex z.1).1 (ofLex z.2).1 with h|h|h
    · simp [h]
    · simp [h]
    · simp [h,h.not_gt,h.ne']
  · decide

def sumNat {f : X → Fin n → ℕ} (p : Build K (fun z : X × Fin n => f z.1 z.2) t) :
    Build K (fun u => ∑ i, f u i) (3+n*(t+17)) := by
  apply Build.limit
  · apply equal (f := fun u => sumRange (f u))
    · unfold sumRange
      exact Build.fold (g := fun u i acc => f u i + acc) (atom .nzero)
        (nadd (((atom .fst).pair (atom .snd).proj₁).seq p) (atom .snd).proj₂)
    · exact fun _ => sumRange_eq _
  · ring_nf; exact le_rfl

abbrev RankIn (r : ℕ) := (Fin r → Priority) × Priority

def precedingCode : Build K (fun z : RankIn r => preceding z.1 z.2)
    (3+r*120) := by
  apply Build.limit
  · apply equal (f := fun z : RankIn r => ∑ j, if z.1 j < z.2 then (1 : ℕ) else 0)
    · apply sumNat
      apply Build.cond
      · apply Build.seq (q := prevTest)
          (f := fun z : RankIn r × Fin r => (z.1.1 z.2,z.1.2)); scalar
      · exact atom .oneNat
      · exact atom .nzero
    · intro z; simp [preceding]
  · norm_num; ring_nf; omega

def offsetCode (n : ℕ) : Build K (fun z : RankIn r =>
    floor r n + 2 * preceding z.1 z.2) (20+r*120) := by
  apply Build.limit
  · exact nadd (natural _) ((pair (natural 2) precedingCode).seq (atom .nmul))
  · omega

def rowCode (n : ℕ) : Build K (fun z : (Fin r → Priority) × (Fin r → Priority) =>
    newRow n z.1 z.2) (1+r*(60+r*120)) := by
  apply Build.limit
  · apply table
    unfold newRow rowHeight
    apply nadd
    swap
    · exact atom .oneNat
    exact (pair (proj₁ (atom .fst)) (Build.read (proj₂ (atom .fst)) (atom .snd))).seq (offsetCode n)
  · ring_nf; omega

abbrev CR (r n : ℕ) := Lab r n × (Fin r → Priority) × (Fin n → Priority)

def columnCode : Build K (fun z : CR r n => newCol z.1 z.2.1 z.2.2)
    (1+n*(100+r*420)) := by
  apply Build.limit
  · apply table
    unfold newCol colHeight
    apply Build.cond
    · exact ((pair (proj₁ (atom .fst)) (atom .snd)).seq locator).empty
    · apply Build.seq (q := offsetCode n)
        (f := fun z : CR r n × Fin n => (z.1.2.1,z.1.2.2 z.2)); scalar
    · exact atom .nzero
  · norm_num; rw [max_eq_left (by omega)]; ring_nf; omega

def newCode : Build K (fun z : Wt m × Wt m × Height m => newKey z.1 z.2.1 z.2.2)
    (1+m*60) := by
  apply Build.limit
  · apply table
    unfold newKey ordered
    exact pair (rsub (Build.read (proj₁ (atom .fst)) (atom .snd))
      (Build.read (proj₁ (proj₂ (atom .fst))) (atom .snd)))
      (Build.read (proj₂ (proj₂ (atom .fst))) (atom .snd))
  · ring_nf; omega

end WLMI.Layer
end

/-! # A costed price adjustment, including all auxiliary orders -/
noncomputable section
namespace WLMI.Layer
open Function
variable {K : Type} [Field K] {r n : ℕ} {D F : Tab K r n} {S : Pair K r n}
  {x y : Wt r} {a b : Height r} {c : Height n} {p q : Wt n}
  {i j u v : Fin r} {e f : Fin n} {T : ℕ}

open Model Model.Build
variable [DecidableEq K] {X : Type} {m d k t : ℕ}

def compCode : Build K (fun z : Wt n × Wt n => dualR z.1 z.2) (1+n*40) := by
  apply Build.limit
  · apply table
    unfold dualR
    apply rsub
    · scalar
    · exact atom .one
  · ring_nf; omega

abbrev InputC (K : Type) (r n : ℕ) := Wt n × Config K r n

abbrev ResetIn (K : Type) (r n : ℕ) := Config K r n × Prices r × Wt n

def reset (z : ResetIn K r n) : Config K r n :=
  (restart z.1.tab z.1.X z.1.Y z.1.A z.1.B z.1.C z.1.2 z.2.1.1 z.2.1.2 z.2.2,z.2.2)

def resetCode : Build K (@reset K r n) (500+r*(400+r*240)+n*(160+r*420)) := by
  apply Build.limit
  · unfold reset restart
    apply share (f := fun z : ResetIn K r n => newKey z.2.1.2 z.1.Y z.1.B)
      (g := fun z V => ((z.1.tab,z.2.1,newRow n V (newKey z.1.X z.2.1.1 z.1.A),
        newRow n V V,newCol z.1.tab.2.2 V (newKey z.1.2 z.2.2 z.1.C)),z.2.2))
    · apply Build.seq (q := newCode)
        (f := fun z : ResetIn K r n => (z.2.1.2,z.1.Y,z.1.B))
      unfold Config.Y Config.B; scalar
    · apply pair
      · apply pair
        · unfold Config.tab; scalar
        · apply pair
          · scalar
          · apply pair
            · apply Build.seq (q := rowCode n) (f := fun z : ResetIn K r n × (Fin r → Priority) =>
                (z.2,newKey z.1.1.X z.1.2.1.1 z.1.1.A))
              apply pair
              · scalar
              · apply Build.seq (q := newCode) (f := fun z : ResetIn K r n × (Fin r → Priority) =>
                  (z.1.1.X,z.1.2.1.1,z.1.1.A))
                unfold Config.X Config.A; scalar
            · apply pair
              · exact (pair (atom .snd) (atom .snd)).seq (rowCode n)
              · apply Build.seq (q := columnCode)
                  (f := fun z : ResetIn K r n × (Fin r → Priority) =>
                    (z.1.1.tab.2.2,z.2,newKey z.1.1.2 z.1.2.2 z.1.1.C))
                apply pair
                · unfold Config.tab; scalar
                · apply pair
                  · scalar
                  · apply Build.seq (q := newCode)
                      (f := fun z : ResetIn K r n × (Fin r → Priority) =>
                        (z.1.1.2,z.1.2.2,z.1.1.C))
                    unfold Config.C; scalar
      · scalar
  · ring_nf; omega

end WLMI.Layer
end

/-! # Time charged to the actual phases and pivots, for every input -/
noncomputable section
namespace WLMI.Layer
open Function
variable {K : Type} [Field K] {r n : ℕ} {D F : Tab K r n} {S : Pair K r n}
  {x y : Wt r} {a b : Height r} {c : Height n} {p q : Wt n}
  {i j u v : Fin r} {e f : Fin n} {T : ℕ}

open Model Model.Build
variable [DecidableEq K] {X : Type} {m d k t : ℕ}

/-- This count is exact even for a label array with duplicates. -/
def defectTest : Build K (fun a : Lab r n => decide (r - (picked a).card = 0))
    (30+n*(60+r*300)) := by
  let h : Build K (fun a : Lab r n => (picked a).card) (3+n*(60+r*300)) := by
    apply Build.limit
    · apply equal (f := fun a : Lab r n =>
        ∑ e, if locate a e = none then (0:ℕ) else 1)
      · apply sumNat
        apply Build.cond
        · exact locator.empty
        · scalar
        · scalar
      · intro a
        have he (e : Fin n) : locate a e = none ↔ e ∉ picked a := by
          cases h : locate a e with
          | some i =>
            have hm : e ∈ picked a := mem_picked.mpr ⟨i,locate_mem h⟩
            simp only [hm,not_true_eq_false,reduceCtorEq]
          | none =>
            refine iff_of_true rfl ?_
            intro hm
            obtain ⟨i,hi⟩ := mem_picked.mp hm
            let d : Fin r → Cand (Fin r) := fun j => if a j = Option.some e then Option.some (0,j) else none
            obtain ⟨u,hu,_⟩ := scan_le (f := d) (i := i) (z := (0,i)) (by simp [d,hi])
            change (scan d).map Prod.snd = none at h
            rw [hu] at h; contradiction
        simp_rw [he,ite_not]
        simp [picked]
    · norm_num; ring_nf; omega
  apply Build.limit
  · exact nEq ((pair (natural _) h).seq (atom .nsub)) (atom .nzero)
  · omega

end WLMI.Layer
end
