import NR53.WispCollect
import NR53.PeakClipped

/-! A sparse table of moving representatives and their new destinations. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Reserve.Strand
open Front OrderTree Splice Finset
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k i j s t l : ℕ} {d : Ids}
variable {H : ℕ} {a : Strip F} {b : Fin n → Fin n} {l₁ : Union.Links}
open Skew.Hubs.Strand
variable {Y : Type} {r : I → X} {A : I → Strip F} {D : I → Ids}
  {K : I → ℕ} {V : I → Links} {L : I → Union.Links} {U : I → ℝ}
  {B : I → Mem ℕ} {C : I → Mem ℕ} {Z : I → Display F}
open Front.Look Scope Reserve.Panel
variable {G : I → Front.Data F} {P : I → Tablet F} {W : I → ℕ}
  {Q : I → Front.Card F} {J : I → ℕ} {Ω : I → Scope.Plate F}
open NR53.OrderTree.Log.Renew
variable {p : Cue.Pool} {q : I → Cue.Pool} {S : I → Surface F} {m₀ n₀ : I → ℕ}
variable {M : I → Splice.Manual F} {V₀ : I → Mem Recall.Label} {A₀ : I → Reserve.Header}
  {W₀ : I → Bool}

abbrev Routes := Mem ℕ × Reserve.Shelf

def migrate (d : Drawer F) (j : ℕ) :=
  decide (branchAt d.1 j = j) && !decide (stageAt d j = j)

def routes (d : Drawer F) (v : Ids) : Routes :=
  (patch 0 (stageAt d) v,gather (migrate d) Reserve.blank v)

def routeHub (d : Routes) (j : ℕ) := if d.2.2 j then d.1 j else j

def host (b : Mem ℕ) (d : Routes) (i : ℕ) := routeHub d (b i)

theorem fixed_routeHub {p : X → Routes} {j : X → ℕ} (q : Fixed F p) (l : Fixed F j) :
    Fixed F (fun i => routeHub (p i) (j i)) :=
  (q.snd.snd.get l).branch (q.fst.get l) l

theorem fixed_host {b : X → Mem ℕ} {p : X → Routes} {j : X → ℕ} (a : Fixed F b)
    (q : Fixed F p) (l : Fixed F j) : Fixed F (fun i => host (b i) (p i) (j i)) :=
  fixed_routeHub q (a.get l)

theorem routes_hit (d : Drawer F) (v : Ids) (j : ℕ) :
    hit (routes d v).2 j ↔ occurs v j ∧ branchAt d.1 j = j ∧ stageAt d j ≠ j := by
  simp only [routes,clear_gather,migrate,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq,
    decide_eq_false_iff_not]

theorem routes_value (d : Drawer F) (v : Ids) (j : ℕ) (h : hit (routes d v).2 j) :
    (routes d v).1 j = stageAt d j :=
  (patch_read ..).trans (ite_eq_left ((routes_hit ..).mp h).1)

/-! Charge each test, each table entry and the insertion into the deduplicated list. -/
section
variable {Z₁ : I → Drawer F}

theorem paid_migrate (a : Paid F r Z₁ T) (j : Paid F r J T)
    (e : ∀ i, (queryRate (Z₁ i).1:ℝ) ≤ T i) :
    Paid F r (fun i => migrate (Z₁ i) (J i)) T :=
  (((paid_branchAt a.fst j (query_budget e)).pair (paid_stageAt a j e)).pair j).thenFixed
    ((Fixed.left.fst.eq Fixed.right).both (Fixed.left.snd.eq Fixed.right).neg) (query_budget e)

theorem paid_routes (a : Paid F r Z₁ T) (d : Paid F r D T)
    (h : Budget T) (b : ∀ i, ((D i).1:ℝ)*queryRate (Z₁ i).1 ≤ T i) :
    Paid F r (fun i => routes (Z₁ i) (D i)) T := by
  apply (a.pair d).seq
  have v : Budget (fun i => (queryRate (Z₁ i).1:ℝ)) := fun i => Nat.one_le_cast.mpr (query_one _)
  refine (paid_patch (u:=fun i => stageAt (Z₁ i)) (Fixed.num 0) Paid.input.snd h v b ?_).pair
    (Reserve.paid_gather (f:=fun i => migrate (Z₁ i)) (fixed_blank.paid _ h)
      Paid.input.snd h v b ?_)
  · exact paid_stageAt Paid.input.fst.fst Paid.input.snd (fun _ => le_rfl)
  exact paid_migrate Paid.input.fst.fst Paid.input.snd (fun _ => le_rfl)

end

/-! One code for reading a sparse routing table on all instance sizes. -/
theorem routes_program (F : Type) [Field F] [DecidableEq F] :
    ∃ (p : Code F (Drawer F × Ids) Routes) (C : ℕ), ∀ s d,
      (p.run (s,d)).1 = routes s d ∧
      (p.run (s,d)).2 ≤ C*((d.1+1)*queryRate s.1) := by
  let I := Drawer F × Ids
  let T := fun z : I => (((z.2.1+1)*queryRate z.1.1:ℕ):ℝ)
  let U := fun z : I => (queryRate z.1.1:ℝ)
  have h : Budget T := fun z => by
    exact Nat.one_le_cast.mpr (Nat.mul_pos (Nat.succ_pos z.2.1) (query_one z.1.1))
  have v : Budget U := fun z => Nat.one_le_cast.mpr (query_one z.1.1)
  have b : ∀ z : I, (z.2.1:ℝ)*U z ≤ T z := fun z => by
    simpa only [T,U,← Nat.cast_mul,Nat.cast_le] using
      Nat.mul_le_mul_right (queryRate z.1.1) (Nat.le_succ z.2.1)
  have a := Paid.input (F:=F) (a:=id (α:=I)) (T:=T)
  have t := paid_routes a.fst a.snd h b
  obtain ⟨p,C,l⟩ := t
  exact ⟨p,C,fun s d => ⟨(l (s,d)).1,by exact_mod_cast
    (show ((p.run (s,d)).2:ℝ) ≤ C*(((d.1+1)*queryRate s.1:ℕ):ℝ) from (l (s,d)).2)⟩⟩

end NR53.Reserve.Strand
