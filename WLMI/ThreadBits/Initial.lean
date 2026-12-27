import WLMI.ThreadBits.StartKit

/-! # Uniform control on both singular and nonsingular starts -/
noncomputable section
namespace WLMI.ThreadBits
open WLMI.History WLMI.Height WLMI.Gauss Matrix
open WLMI.Twin (tree vec same)
variable {K : Type} [Field K] [DecidableEq K] {C : Machine K}
variable {n r t b j l R k : ℕ}

theorem Runs.mono {c : Twin.Tree} {x y : V} (h : Runs C b c x y) (hb : b ≤ k) :
    Runs C k c x y := ⟨C.mono h.check hb,h.value⟩

namespace Start

abbrev field (C : Machine K) (x : Fin n → K) := (vec (Fin n) C.link).repr (K:=ℚ) x

theorem uncast {X Y : Type} {f g : X → Y} {a : ℕ}
    (h : Model.Build K f a = Model.Build K g a) (p : Model.Build K g a) (he : f = g) :
    tree (h.mpr p).program = tree p.program := by
  subst f
  rfl

theorem scale (A : Mat K r n) (x : Fin n → K) (ha : Table C.g A b) :
    Runs C b (tree (Wood.scaleCode (K:=K) (r:=r) (n:=n)).program)
      (.prod (C.matrix A) (field C x)) (C.matrix (A * diagonal x)) := by
  refine ⟨?_,C.repr (p:=Wood.scaleCode) (Twin.Proofs.WLMI.Wood.scaleCode C.link) (A,x)⟩
  apply C.table; intro i
  apply C.table; intro j
  rw [uncast]
  case he => funext z; simp only [mul_diagonal]
  apply C.times
  · rfl
  · exact C.free rfl
  · simp only [Gauss.cell,Model.Build.read,Model.Build.proj₁,Model.Build.proj₂,Model.Build.pair,
      Model.Build.seq,Model.Build.atom,Twin.tree,Twin.instruction,C.out_pair,C.out_seq,C.out_read,
      C.out_fst,C.out_snd,Twin.Value.fst,Twin.Value.snd,Twin.Value.natural]
    exact C.cells (X:=A) ha i j

def totalSize (C : Machine K) (n b j : ℕ) := b+j+C.g.loss+b+C.g.loss+n

def price (C : Machine K) (Q : MM.Square) (n r b j : ℕ) :=
  max (fee C Q r b) (check C Q r (totalSize C n b j))

theorem initTrace {Q : MM.Square} {T : Skin.Kit K n r t} (ht : Equipped C Q T)
    (A B : Mat K r n) (x : Fin n → K)
    (ha : Table C.g A b) (hb : Table C.g B b) (hx : Letters C.g x j) :
    C.safe (price C Q n r b j) (tree (Skin.Final.initCode T).program)
      (.prod (C.matrix A) (.prod (C.matrix B) (field C x))) := by
  let k := price C Q n r b j
  have hb₁ : fee C Q r b ≤ k := le_max_left ..
  have hb₂ : check C Q r (totalSize C n b j) ≤ k := le_max_right ..
  have hb₀ : b ≤ k := (Nat.le_add_right _ _).trans hb₁
  let p := Inverse.left C (k:=k) (C.matrix A) (.prod (C.matrix B) (field C x))
  let q := Inverse.right C (k:=k) (C.matrix A) (.prod (C.matrix B) (field C x))
  have w := (q.seq (Inverse.left C _ _)).seq (Product.transpose C B)
  have u := (p.pair (q.seq (Inverse.right C _ _))).seq ((scale A x ha).mono hb₀)
  have v := (u.pair w).seq ((ht.inner (A*diagonal x) Bᵀ hb.transpose).mono hb₁)
  have hD : Table C.g (Skin.total A B x) (totalSize C n b j) := by
    have h := (ha.scale hx).times hb.transpose
    rw [Fintype.card_fin] at h
    exact h
  have d := v.seq ((ht.invert (Skin.total A B x) hD).mono hb₂)
  apply C.pair
  · exact Runs.use _ (w.pair d) (C.mono (ht.front Bᵀ _ hb.transpose) hb₁)
  · exact C.free rfl

end Start
end WLMI.ThreadBits
