import WLMI.NumberHeight.Protection

/-! # An interpolation row uses a fixed pair of factors at every step -/
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 4000
namespace WLMI.NumberHeight
open Height PivotBits Design WeightBits
open ThreadBits (Poly)
variable {K : Type} [Field K] [DecidableEq K] {g : Gauge K} {N a b i j k m : ℕ}
  {X Y Z : Ty} {s : Fin N → K} {w : Design.Name → ℕ} {h : 0 < N}
  {p : Expr X Y} {q : Expr Y Z}
open ColorHeight
set_option linter.unusedSectionVars false
namespace Basis

abbrev Args := Ty.bit ⊗ₜ .field ⊗ₜ .field
abbrev Data := Ty.tab .field
abbrev Body (X : Ty) := Ty.pair (Ty.pair X (.pair .nat Data)) .nat

def update (r : Expr (X ⊗ₜ .nat) Args) : Step X Data :=
  let v : Expr (Body X) Args := .seq
    (.pair (.seq (.atom .fst) (.atom .fst))
      (.seq (.seq (.atom .fst) (.atom .snd)) (.atom .fst))) r
  let old : Expr (Body X) Data :=
    .seq (.seq (.atom .fst) (.atom .snd)) (.atom .snd)
  let k : Expr (Body X) .nat := .atom .snd
  let cur := Expr.read old k
  let adj := Expr.ite (.seq (.pair k (.atom .zero)) (.atom .eq)) (.atom .kzero)
    (.read old (.seq (.pair k (.atom .one)) (.atom .sub)))
  let a := Expr.seq (.seq v (.atom .snd)) (.atom .fst)
  let b := Expr.seq (.seq v (.atom .snd)) (.atom .snd)
  let c := Expr.seq (.seq (.pair a b) (.atom .ksub)) (.atom .kinv)
  let val := Expr.seq (.pair adj (.seq (.pair cur b) (.atom .kmul))) (.atom .ksub)
  .table (.ite (.seq v (.atom .fst)) cur (.seq (.pair c val) (.atom .kmul)))

variable {r : Expr (X ⊗ₜ .nat) Args}

theorem control (u : Controlled r) : Controlled (update r) := by
  unfold update
  dsimp only
  repeat' first
    | exact u | apply Controlled.table | apply Controlled.seq
    | apply Controlled.read | apply Controlled.pair | apply Controlled.ite
    | exact Controlled.atom trivial

def next (v : Bool × K × K) (A : Fin N → K) (k : Fin N) :=
  if v.1 then A k else
    (v.2.1 - v.2.2)⁻¹ * ((if k.val = 0 then 0 else A ⟨k.val-1,by omega⟩) -
      A k * v.2.2)

theorem formula (r : Expr (X ⊗ₜ .nat) Args) (h : 0 < N) (s : Fin N → K)
    (w : Design.Name → ℕ) (x : X.val K N) (t : ℕ) (y : Fin N → K) :
    (update r).eval h s w (x,t,y) = next (r.eval h s w (x,t)) y := by
  funext k
  have he : k.val-1 < N := by omega
  let v := r.eval h s w (x,t)
  change (if v.1 then y (addr h k.val) else
    (v.2.1 - v.2.2)⁻¹ * ((if decide (k.val = 0) then 0 else y (addr h (k.val-1))) -
      y (addr h k.val) * v.2.2)) = next v y k
  simp [next,addr,k.isLt,he]

def Factors (v : Bool × K × K) (z : K) :=
  z = v.2.2 ∨ z = (v.2.1 - v.2.2)⁻¹

theorem next_gate (v : Bool × K × K) (A : Fin N → K) (k : Fin N) :
    Gate (Contains K N Data A) (Factors v) 3 (next v A k) := by
  let S := Contains K N Data A
  have r (u : Fin N) : Gate S (Factors v) 0 (A u) := .read ⟨u,rfl⟩
  unfold next
  split
  · exact (r k).mono (by decide)
  have a : Gate S (Factors v) 0
      (if k.val = 0 then 0 else A ⟨k.val-1,by omega⟩) := by
    split
    · exact .zero
    · exact r _
  rw [sub_eq_add_neg _ (A k * _),mul_comm (A k)]
  exact (a.pad.add ((r k).mul (.inl rfl)).neg).mul (.inr rfl)

theorem linear (u : Tame r) : Linear (update r) := by
  obtain ⟨f,hf,uf⟩ := u
  have a := hf.add ((((hf.add hf).add .id).add (.const 1)))
  refine ⟨_,(ThreadBits.Poly.const 3).mul (((a.add .id).add .id).add (.const 1)),?_⟩
  intro K _ _ g N i s w h e x hx t ht b y hy
  let v := r.eval h s w (x,t)
  have hv : Fits g N (f i) Args v := (uf h e (x,t) (by rw [Fits]; exact ⟨hx,e.value ht.le⟩)).2
  simp only [Fits] at hv
  have c : Joint g (Factors v) (f i + (f i + f i + i + 1) + i) :=
    (Joint.both hv.2.2 (hv.2.1.sub hv.2.2).inv).mono (by have := e.loss; omega)
  have d : Joint g (Contains K N Data (next v y))
      (b + 3*(f i + (f i + f i + i + 1) + i + g.loss + 1)) := by
    apply hy.all.advance c
    rintro _ ⟨k,rfl⟩
    exact next_gate _ _ _
  rw [formula]
  have h' : Stored g N (b + 3*(f i + (f i + f i + i + 1) + i + g.loss + 1))
      Data (next v y) := ⟨fun j => Size.of_joint d ⟨j,rfl⟩,d⟩
  apply h'.mono
  have := e.loss
  omega

end Basis
end WLMI.NumberHeight
