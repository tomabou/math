import WLMI.ThreadBits.DenseChart

/-! # The concrete choices of the normalization command -/
noncomputable section
namespace WLMI.ThreadBits.Dense
open WLMI.History WLMI.Height WLMI.Gauss WLMI.Flag
open WLMI.Twin (tree vec same)
variable {K : Type} [Field K] [DecidableEq K] (C : Machine K)
variable {n m b j t k a d u J : ℕ}

theorem multiply (P : MM.Product K n (n+n) n t) (M : Sq K n) (A : Family K n)
    (h : Product.Charged C k P M (Flag.front A)) :
    C.safe k (tree (Flag.multiplyFamily P).program) (.prod (C.matrix M) ((family C n).repr A)) := by
  apply C.seq
  · apply Runs.use (Product.inputs C M (Flag.front A))
    · apply Runs.pair
      · exact ⟨C.free rfl,C.out_fst _⟩
      · apply Runs.seq (y:=(family C n).repr (K:=ℚ) A)
        · exact ⟨C.free rfl,C.out_snd _⟩
        · exact ⟨C.free rfl,C.repr (p:=Flag.frontCode)
            (Twin.Proofs.WLMI.Flag.frontCode C.link) A⟩
    · exact h
  · exact C.free rfl

def fee (F : MM.Family a a a (a+a+d)) (n b : ℕ) :=
  max (Inverse.price C F n b) (Product.fee C F.rule n b)

theorem normalize (L : Laws C) (F : MM.Family a a a (a+a+d)) (ha : 0 < a)
    (hn : 0 < n) (M : Sq K n) (A : Family K n) (hm : Table C.g M b)
    (hA : Table C.g A b) :
    let E := Gauss.fast (K:=K) F ha hn le_rfl le_rfl
    let P := Fast.wide (Gauss.scheme (K:=K) F ha (2*n)) hn (show n ≤ n+n by omega)
    C.safe (fee C F n b) (tree (Flag.normalizeCode E P).program)
      (.prod (C.matrix M) ((family C n).repr A)) := by
  intro E P
  apply Runs.use (.prod (C.matrix (M⁻¹ : Sq K n)) ((family C n).repr A))
  · apply Runs.pair
    · apply Runs.seq (y:=C.matrix M)
      · exact ⟨C.free rfl,C.out_fst _⟩
      · exact ⟨C.mono (Inverse.invert C L F ha hn le_rfl hm) (le_max_left ..),
          C.repr (p:=Flag.invCode E)
            (Twin.Proofs.WLMI.Flag.invCode C.link E E
              (Twin.Proofs.WLMI.Gauss.fast C.link F ha hn le_rfl le_rfl)) M⟩
    · exact ⟨C.free rfl,C.out_snd _⟩
  · apply C.mono _ (le_max_right ..)
    apply multiply C P
    exact Product.fast C F ha hn (show n ≤ n+n by omega) (.inr (hA.select Flag.untag))

theorem glass (L : Laws C) (F : Flag.Tiers.Sharp) (hn : 0 < n) (hu : n ≤ u^10) (hj : n ≤ 2^J) :
    Ready C (Flag.Tiers.glass F hn hu hj) (fee C (a:=1000) (d:=251) F n) := by
  constructor
  intro b M A hm hA
  exact ⟨normalize C L (a:=1000) (d:=251) F (by decide) hn M A hm hA,
    C.repr (p:=Flag.Tiers.glass F hn hu hj)
      (Twin.Proofs.WLMI.Flag.Tiers.glass C.link F hn hu hj) (M,A)⟩

theorem regular (L : Laws C) (F : Flag.Tiers.Sharp) (hn : 0 < n) (hu : n ≤ u^22) (hj : n ≤ 2^J) :
    Ready C (Skin.Local.regular F hn hu hj) (fee C (a:=1000) (d:=251) F n) := by
  constructor
  intro b M A hm hA
  exact ⟨normalize C L (a:=1000) (d:=251) F (by decide) hn M A hm hA,
    C.repr (p:=Skin.Local.regular F hn hu hj)
      (Twin.Proofs.WLMI.Skin.Local.regular C.link F hn hu hj) (M,A)⟩

end WLMI.ThreadBits.Dense
