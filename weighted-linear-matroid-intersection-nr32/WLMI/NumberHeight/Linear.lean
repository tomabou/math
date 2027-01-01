import WLMI.NumberHeight.Primitive
import WLMI.NumberHeight.Pools

/-! # Bounded iteration with an additive increase in the joint height -/
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 4000
namespace WLMI.NumberHeight
open Height PivotBits Design WeightBits
open ThreadBits (Poly)
variable {K : Type} [Field K] [DecidableEq K] {g : Gauge K} {N a b i j k m : ℕ}
  {X Y Z : Ty} {s : Fin N → K} {w : Design.Name → ℕ} {h : 0 < N}
  {p : Expr X Y} {q : Expr Y Z}

abbrev Step (X Y : Ty) := Expr (X ⊗ₜ .nat ⊗ₜ Y) Y

def Linear (z : Step X Y) := ∃ f, Poly f ∧
  ∀ {K : Type} [Field K] [DecidableEq K] {g : Gauge K} {N i : ℕ}
    {s : Fin N → K} {w : Design.Name → ℕ} (h : 0 < N), Limits g s w i →
    ∀ x : X.val K N, Fits g N i X x → ∀ t, t < N → ∀ b (y : Y.val K N),
    Stored g N b Y y → Stored g N (b+f i) Y (z.eval h s w (x,t,y))

variable {z : Step X Y}

theorem Linear.real (z : Step X .real) : Linear z :=
  ⟨_,.const 0,fun _ _ _ _ _ _ _ _ _ => ⟨trivial,void (by intro; rw [Contains]; simp)⟩⟩

theorem Linear.previous : Linear (X:=X) (Y:=Y) (.seq (.atom .snd) (.atom .snd)) :=
  ⟨_,.const 0,fun _ _ _ _ _ _ _ _ y => y⟩

theorem Linear.ite {v : Step X Y} (c : Expr (X ⊗ₜ .nat ⊗ₜ Y) .bit)
    (u : Linear z) (r : Linear v) : Linear (.ite c z v) := by
  obtain ⟨f,hf,uf⟩ := u
  obtain ⟨d,hd,ud⟩ := r
  refine ⟨_,hf.sup hd,?_⟩
  intro K _ _ g N i s w h e x hx t ht b y hy
  rw [Expr.eval]; split
  · exact (uf h e x hx t ht b y hy).mono (Nat.add_le_add_left (le_max_left ..) _)
  · exact (ud h e x hx t ht b y hy).mono (Nat.add_le_add_left (le_max_right ..) _)

theorem Linear.from_fresh {v : Expr (X ⊗ₜ .nat) Y} (hv : Tame v)
    (he : ∀ {K : Type} [Field K] [DecidableEq K] {N : ℕ} (h : 0 < N) (s : Fin N → K)
      (w : Design.Name → ℕ) x t y, z.eval h s w (x,t,y) = v.eval h s w (x,t)) :
    Linear z := by
  obtain ⟨f,hf,u⟩ := hv
  refine ⟨_,cap_poly Y hf,?_⟩
  intro K _ _ g N i s w h e x hx t ht b y _
  rw [he]
  exact ((u h e (x,t) (by rw [Fits]; exact ⟨hx,e.value ht.le⟩)).2.store e).mono
    (Nat.le_add_left ..)

def after (Y : Ty) (f d : ℕ → ℕ) (i : ℕ) := i + cap Y i (f i) + i*d i

theorem Tame.loop (u : Tame p) (v : Tame z) (a : Linear z) : Tame (.loop p z) := by
  obtain ⟨f,hf,uf⟩ := u
  obtain ⟨d,hd,ud⟩ := a
  obtain ⟨r,hr,er,ur⟩ := v.take
  have hw : Poly (after Y f d) :=
    (ThreadBits.Poly.id.add (cap_poly Y hf)).add (ThreadBits.Poly.id.mul hd)
  have ew (i : ℕ) : i ≤ after Y f d i := by unfold after; omega
  refine ⟨_,chain hw hr ew,?_⟩
  intro K _ _ g N i s w h e x hx
  obtain ⟨ua,ub⟩ := uf h e x hx
  let run := iterate (fun t y => z.eval h s w (x,t,y)) (p.eval h s w x)
  have aux (t : ℕ) (ht : t ≤ N) :
      Stored g N (cap Y i (f i) + t*d i) Y (run t) := by
    induction t with
    | zero => rw [Nat.zero_mul,Nat.add_zero]; exact ub.store e
    | succ t ih =>
      rw [Nat.succ_mul,← Nat.add_assoc]
      exact ud h e x hx t ht _ _ (ih (by omega))
  have hold (t : ℕ) (ht : t ≤ N) : Fits g N (after Y f d i) Y (run t) := by
    refine (aux _ ht).fits.mono ?_
    unfold after
    exact Nat.add_le_add (Nat.le_add_left ..) (Nat.mul_le_mul_right _ (ht.trans e.bound))
  rw [Inspect,Expr.eval]
  refine ⟨⟨ua.mono (le_trans ?_ (er _)),?_⟩,(hold _ le_rfl).mono (er _)⟩
  · unfold after cap; omega
  intro t ht
  exact (ur h (e.mono (ew i)) (x,t,run t) (by
    rw [Fits,Fits]
    exact ⟨hx.mono (ew _), (e.mono (ew _)).value ht.le, hold t ht.le⟩)).1

end WLMI.NumberHeight
