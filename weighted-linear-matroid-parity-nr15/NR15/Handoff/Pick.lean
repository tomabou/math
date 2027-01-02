import NR15.Handoff.State

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Handoff

open NR53 Matrix Finset NR53.Wedge NR53.Phys NR53.Front NR53.Repair
open NR15.Ridge NR15.Volume NR15.Journal
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n d t H N h J u l b k j₀ i₀ : ℕ}
 {i j a : Fin n} {S C U : Set (Fin n)} {g g' : Fin n → Fin n}
 {G K : Matrix (Fin n) (Fin n) F} {x y : Fin n → F} {γ : Fin n → Bool}
 {A B V W : Grid F} {p : Mouth.Scale} {z z' : Cabinet F} {f : Mem Bool} {r : Ids}
 {ι : Type*} {T : ι → ℝ} {δ : ℝ}


def Marked (S : Set (Fin n)) (f : Mem Bool) := ∀ i : Fin n, f i.val ↔ i ∈ S

def ids (f : Mem Bool) (u : ℕ) := NR53.enumerate f u

theorem ids_spec (f : Mem Bool) (u : ℕ) : NR53.Lists f u (ids f u) :=
  enumerate_spec f u

theorem amount (f : Mem Bool) (u : ℕ) : (ids f u).1 ≤ u := (Compact.built f u).bound

theorem select (m : Marked S f) (u₀ : u ≤ n) :
    (ids f u).1 = #(S.toFinset.filter fun i => i.val < u) := by
  have e : (ids f u).1 = #((range u).filter fun i => f i) := (Compact.built f u).size
  rw [e]
  refine (card_bij (fun (i : Fin n) _ => i.val) ?_ ?_ ?_).symm
  · intro i t
    obtain ⟨r,s⟩ := mem_filter.mp t
    exact mem_filter.mpr ⟨mem_range.mpr s,(m i).mpr (Set.mem_toFinset.mp r)⟩
  · exact fun _ _ _ _ y => Fin.ext y
  intro i t
  obtain ⟨r,s⟩ := mem_filter.mp t
  let j : Fin n := ⟨i,(mem_range.mp r).trans_le u₀⟩
  exact ⟨j,mem_filter.mpr ⟨Set.mem_toFinset.mpr ((m j).mp s),mem_range.mp r⟩,rfl⟩

theorem charges (m : Marked S f) (b₀ : b ≤ n) (e : n ≤ p.1.1)
    (z : b = p.2.1) (w : b ≤ 2*p.1.2) :
    n*(ids f b).1 + b*(ids f n).1 ≤ Mouth.mass p S := by
  rw [select m b₀,select m le_rfl,(filter_eq_self (p:=fun i : Fin n => i.val < n)).mpr (fun i _ => i.isLt),Mouth.measure,← z]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ e) (Nat.mul_le_mul_right _ w)

theorem pay_ids (v : ι → Mem Bool × ℕ) (b₀ : Budget T) (e : ∀ i, ((v i).2:ℝ) ≤ T i) :
    Paid F v (fun i => ids (v i).1 (v i).2) T := by
  have x := Fixed.var (X:=(Mem Bool × ℕ) × ℕ) (F:=F)
  exact Fixed.right.enumerate (x.fst.fst.get x.snd) v b₀ e


end NR15.Handoff
