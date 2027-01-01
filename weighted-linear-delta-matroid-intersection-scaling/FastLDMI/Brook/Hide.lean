import FastLDMI.Brook.Site

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Brook
open Arms Polar Gale Coast Arms.TJ Shoal Crag Reef
open Global.Finder
noncomputable section

variable {U V K : Type} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V] [Field K]
    {h q m : V → V} {B : Matrix V V K} {s t H δ : Finset V} {Q : V → ℤ}
    {f g x y : V → K} {A : Site V K} {p u : V} {l : List V}
    {d : Axis V} {n c k j : ℕ} {i i' : Fin n} {P R L : List (Fin n)}
    {F : TF.Book V K n} {o : TJ.Extended.Reply V K}
    {ι : U → V} {π : V → U} {price : U → ℤ} {S : Slots U}
    {k₀ p₀ i₀ : U} {x₀ : U → K}
    {e₀ : Fen.Frame δ ι π} {y₀ : ∀ i, Q (ι i) = price i}
    {b₀ : Colors B univ Q} {a₀ : Mono A.zone Q A.normal}

variable {w : Built h q B A H δ m F o c}


/-- A column omitted by the terminal engine, or an isolated unit response
of an auxiliary axis whose contact lies outside this block. -/
def Removed (δ : Finset V) (m : V → V) (A : Site V K)
    (o : TJ.Extended.Reply V K) (j : ℕ) :=
  o.omitColumn j = true ∨ ∃ u, exposed δ m A u ∧ o.label u = some j

def kept (δ : Finset V) (m : V → V) (A : Site V K) (o : TJ.Extended.Reply V K) (j : ℕ) : Bool :=
  by
    classical
    exact decide (¬ Removed δ m A o j)

@[simp] theorem kept_eq : kept δ m A o j ↔ ¬Removed δ m A o j := by
  classical
  simp [kept]

namespace Built
include w

theorem vanishes (b : blank δ g) (e : Removed δ m A o i.val) :
    g ⬝ᵥ F.arm i = 0 := by
  rcases e with h|⟨u,b',d⟩
  · exact Shield.vanish (fun _ m => b _ (mem_filter.mp m).2.1) (w.hidden.vanish i h)
  obtain ⟨j,y,t,_⟩ := w.isolated u b'
  obtain rfl : j = i := Fin.ext (Option.some.inj (y.symm.trans d))
  rw [t,Star.dot_unit,b _ b'.2.1]

theorem disappears (b : kept δ m A o i.val) (k : exposed δ m A u) :
    F.arm i u = 0 := by
  obtain ⟨j,d,_,v⟩ := w.isolated u k
  exact v i fun e => kept_eq.mp b (Or.inr ⟨u,k,by rw [e,d]⟩)

theorem revise (b : blank (erased δ m A.zone) g) :
    ∃ x, blank δ x ∧ ∀ i : Fin n, kept δ m A o i.val → x ⬝ᵥ F.arm i = g ⬝ᵥ F.arm i := by
  let t := g o.pivot / A.normal o.pivot
  let y := g - t • A.normal
  have j : y o.pivot = 0 := by simp [y,t,div_mul_cancel₀ _ w.pivot.2]
  refine ⟨drop δ y,Shield.blank_drop _ _,fun i d => ?_⟩
  have u : y ⬝ᵥ F.arm i = g ⬝ᵥ F.arm i := by
    unfold y
    rw [sub_dotProduct,smul_dotProduct,(w.full.inside i).2,smul_zero,sub_zero]
  refine Eq.trans ?_ u
  apply Finset.sum_congr rfl
  intro v _
  by_cases n : v ∈ δ
  · rw [drop,if_pos n,zero_mul]
    by_cases h : v ∈ A.zone
    · by_cases a : m v ∈ A.zone
      · have f : v ∈ erased δ m A.zone := mem_filter.mpr ⟨h,n,a⟩
        simp [y,b _ f,w.zero _ f]
      by_cases c : A.normal v = 0
      · rw [w.disappears d ⟨h,n,a,c⟩,mul_zero]
      rw [←w.forced _ h n c,j,zero_mul]
    rw [(w.full.inside i).1 _ h,mul_zero]
  rw [drop,if_neg n]

end Built


end
end FastLDMI.Brook
