import FastLDMI.Shoal.Stop

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Shoal
open Arms Polar Port Gale Coast Star
open Arms.Portal
noncomputable section

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {h q : V → V} {B : Matrix V V K} {s t u d H : Finset V}
    {f g x y : V → K} {i j k : V} {A X Y : Site V K}
    {L P R N : List (Site V K)} {p : V}

variable {l r : List V} {D E : List (Slot V K)}

open TF
variable {m : V → V} {n : ℕ} {F : Book V K n} {j₀ : Fin n → V}

namespace Stop
variable {e e' : Stop V n} (z : Plan h q B A p H l r P t)
    (b : TJ.Many.Rule q B t ∅ m l B F j₀)
include z b


/-- The same argument works over the two-element field. -/
theorem no_shadow {a : Fin n} (d : F.before x a) (o : x ⬝ᵥ F.arm a = 0)
    (q₀ : Packet q t s) (k : F.pick a ⊆ s)
    (y : i ∈ l) (c : l.idxOf i ≤ l.idxOf (j₀ a)) :
    x ⬝ᵥ echo B s (B i) = 0 := by
  by_contra v
  obtain ⟨r,_,p⟩ := b.usable a
  have sig := (q₀.broken z.tail.clean).signal (B i)
  have h (u) (m : F.starts u a) (n : u ⬝ᵥ echo B s (B i) ≠ 0) :=
    b.best _ (blank _ _ _) _ m _ k q₀ i y c ((sig _).mpr n)
  have g (e : F.pick a = s ∧ i = j₀ a) (u) (m : F.starts u a) :
      u ⬝ᵥ echo B s (B i) ≠ 0 := by
    apply (sig _).mp
    rw [←e.1,e.2]
    exact b.first _ (blank _ _ _) _ m
  by_cases l : r ⬝ᵥ echo B s (B i) = 0
  · exact g (h _ (Book.starts_add p d o 1)
      (by rw [add_dotProduct,l,zero_add,one_smul];exact v)) _ p l
  exact g (h _ p l) _ (Book.starts_add p d o (-(r ⬝ᵥ echo B s (B i)) / (x ⬝ᵥ echo B s (B i))))
    (by rw [add_dotProduct,smul_dotProduct,smul_eq_mul,div_mul_cancel₀ _ v,add_neg_cancel])

end Stop


end
end FastLDMI.Shoal
