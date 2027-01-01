import WLMI.ThreadBits.DenseGlass

/-! # Both panel sizes in the Woodbury implementation -/
noncomputable section
namespace WLMI.ThreadBits.Woodbury
open WLMI.History WLMI.Height WLMI.Gauss
open WLMI.Twin (tree)
variable {K : Type} [Field K] [DecidableEq K]
variable {n r t b k a d s : ℕ}

structure Stock (C : Machine K) (F : MM.Family a a a (a+a+d)) (s : ℕ)
    (P : MM.Product K n r r t) (Q : MM.Product K r r n t)
    (J : Model.Build K (fun A : Sq K r => A⁻¹) t) : Prop where
  front : ∀ {b} (X : Mat K n r) (Y : Sq K r), Table C.g X b →
    Product.Charged C (Product.fee C F.rule s b) P X Y
  inner : ∀ {b} (X : Mat K r n) (Y : Mat K n r), Table C.g Y b →
    Runs C (Product.fee C F.rule s b) (tree Q.program)
      (.prod (C.matrix X) (C.matrix Y)) (C.matrix (X*Y))
  invert : ∀ {b} (X : Sq K r), Table C.g X b →
    Runs C (Inverse.price C F s b) (tree J.program) (C.matrix X) (C.matrix (X⁻¹ : Sq K r))

theorem stock (C : Machine K) (L : Laws C) (F : MM.Family a a a (a+a+d))
    (ha : 0 < a) (hs : 0 < s) (hr : r ≤ s)
    (P : MM.Product K n r r t) (Q : MM.Product K r r n t)
    (J : Model.Build K (fun A : Sq K r => A⁻¹) t)
    (hp : tree P.program = tree (Gauss.tall (MM.padProduct hr (Nat.le_add_right n s) hr
      (Fast.wide (Gauss.scheme (K:=K) F ha (2*s)) hs (Nat.le_add_left s n)))).program)
    (hq : tree Q.program = tree (MM.padProduct hr hr (Nat.le_add_right n s)
      (MM.sandwich (Gauss.scheme (K:=K) F ha (2*s)) hs (Nat.le_add_left s n))).program)
    (hj : tree J.program = tree (Flag.invCode (Gauss.fast (K:=K) F ha hs hr hr)).program) :
    Stock C F s P Q J := by
  let R := Gauss.scheme (K:=K) F ha (2*s)
  have h₁ : n ≤ n+s := Nat.le_add_right n s
  have h₂ : s ≤ n+s := Nat.le_add_left s n
  let W := MM.sandwich R hs h₂
  let E := Gauss.fast (K:=K) F ha hs hr hr
  constructor
  · intro b X Y hx
    unfold Product.Charged
    rw [hp]
    let V := Fast.wide R hs h₂
    apply Product.tall C (MM.padProduct hr h₁ hr V) X Y
    apply Product.pad C hr h₁ hr V
    exact Product.fast C F ha hs h₂ (.inr (hx.transpose.resize _ _))
  · intro b X Y hy
    rw [hq]
    have er := Twin.Proofs.WLMI.Gauss.scheme C.link F ha (2*s)
    have ew := Twin.Proofs.WLMI.MM.sandwich C.link R R er hs h₂
    refine ⟨?_,C.repr (p:=MM.padProduct hr hr h₁ W)
      (Twin.Proofs.WLMI.MM.padProduct C.link hr hr h₁ W W ew) (X,Y)⟩
    apply Product.pad C hr hr h₁ W
    exact Product.sandwich C F ha hs h₂ (.inr (hy.resize _ _))
  · intro b X hx
    rw [hj]
    have e := Twin.Proofs.WLMI.Gauss.fast C.link F ha hs hr hr
    exact ⟨Inverse.invert C L F ha hs hr hx,
      C.repr (p:=Flag.invCode E) (Twin.Proofs.WLMI.Flag.invCode C.link E E e) X⟩

end WLMI.ThreadBits.Woodbury
