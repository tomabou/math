import GeneralMatching.Fresh.Read

/-!
# 参照されるビットの範囲と一様性

行、列、桁の組と連続した添字の間の全単射を与える。
従って一様な有限ビット列を表に区切ると、表全体の一様分布になる。
`streamOf` は期待値を表すための標準的な延長である。プログラムには現れない。
-/

namespace GM.Fresh

def count (G : Graph) := Phase.fuel G.n * (2*G.n+G.m) * Coins.digits G
abbrev Prefix (G : Graph) := Fin (count G) → Bool
def cut (G : Graph) (a : Stream) : Prefix G := fun i => a i
def streamOf {G : Graph} (p : Prefix G) : Stream := fun i =>
  if hi : i < count G then p ⟨i,hi⟩ else false

abbrev Coordinates (G : Graph) :=
  Fin (Phase.fuel G.n) × Coins.Slots G × Fin (Coins.digits G)

noncomputable def indexEquiv (G : Graph) : Coordinates G ≃ Fin (count G) :=
  Equiv.ofBijective (fun x : Coordinates G =>
    (⟨address (2*G.n+G.m) (Coins.digits G) x.1 x.2.1 x.2.2,
      address_lt x.1.isLt x.2.1.isLt x.2.2.isLt⟩ : Fin (count G))) (by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,?_⟩
    · rintro ⟨i,j,k⟩ ⟨i',j',k'⟩ e
      obtain ⟨r,s,t⟩ := address_inj j.isLt k.isLt j'.isLt k'.isLt (congrArg Fin.val e)
      exact Prod.ext (Fin.ext r) (Prod.ext (Fin.ext s) (Fin.ext t))
    · simp [Coordinates,Coins.Slots,count,Nat.mul_assoc])

noncomputable def groupBits (G : Graph) : Prefix G ≃ Coins.Table G where
  toFun p i j k := p (indexEquiv G (i,j,k))
  invFun t i := let x := (indexEquiv G).symm i; t x.1 x.2.1 x.2.2
  left_inv p := funext fun i => congrArg p ((indexEquiv G).apply_symm_apply i)
  right_inv t := by funext i j k; dsimp; rw [Equiv.symm_apply_apply]

theorem cells_streamOf {G : Graph} (p : Prefix G) :
    cells G (streamOf p) = groupBits G p := by
  funext i j k
  unfold cells streamOf count
  rw [dif_pos (address_lt i.isLt j.isLt k.isLt)]
  rfl

theorem cells_cut (G : Graph) (a : Stream) :
    cells G (streamOf (cut G a)) = cells G a := by
  rw [cells_streamOf]; rfl

end GM.Fresh

