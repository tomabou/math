import Rank2.Forest.GridTest

/-! Two trials suffice. Test zero first, so a previously absent variable
stays absent. This will preserve inclusion-minimality. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Triple
open Matrix Pencil Transfer Internal Large Large.Scheme Run Code

variable {K : Type} [Field K] {m k N w H G b : ℕ} {x y : Fin m → K}
    {D : Mid k K} {α z : K} {g : Gauge K} {σ : Fin k ↪ Fin m}

theorem allowed_height (hb : 2 ≤ b) (ha : height g α ≤ b) (hz : Allowed α z) :
    height g z ≤ b := by
  rcases hz with rfl|rfl|rfl
  · exact (height_zero g).trans hb
  · exact (height_one g).trans hb
  · exact ha

theorem amend_height (hy : Stage.Bounded g b y) (hz : height g z ≤ b) (i : Fin m) :
    Stage.Bounded g b (Function.update y i z) := by
  intro j
  by_cases he : j = i
  · simpa [he] using hz
  · simpa [he] using hy j

variable [DecidableEq K]

def amend (i : Fin m) (z : Code (Frame m k) Scalar) : Code (Frame m k) (Frame m k) :=
  .pair .fst (.write .snd (.addr i) z)

def move (u : Scheme N w H G) (σ : Fin k ↪ Fin m) (i : Fin k) :
    Code (Frame m k) (Frame m k) :=
  let p := amend (k := k) (σ i) (.lit false)
  let q := amend (k := k) (σ i) (.lit true)
  .cond (p.seq (trial u σ)) p (.cond (q.seq (trial u σ)) q
    (amend (σ i) (.seq .fst (.seq .snd .snd))))

def moveW (w : ℕ) := 10*w+16

theorem move_ok (u : Scheme N w H G) (hk : Fintype.card (Line k) ≤ N)
    (hD : Small g b D) (ha : Third α) (hb : 2 ≤ b)
    (hx : Stage.Bounded g b x) (hy : Stage.Bounded g b y) (hr : good D σ x y) (i : Fin k) :
    ∃ z, Meets ((move u σ i).run (height g) ((D,x,α),y))
      ((D,x,α),Function.update y (σ i) z) (moveW w) (roof N H G b 5) ∧
      good D σ x (Function.update y (σ i) z) ∧ Allowed α z ∧ (y (σ i) = 0 → z = 0) := by
  let p := amend (k := k) (σ i) (.lit false)
  let q := amend (k := k) (σ i) (.lit true)
  let l := amend (k := k) (σ i) (.seq .fst (.seq .snd .snd))
  let a : Frame m k K := ((D,x,α),y)
  let M : K → Frame m k K := fun z => ((D,x,α),Function.update y (σ i) z)
  let h := roof N H G b 5
  have hh : 2 ≤ h := hb.trans (roof_mono N H G b (show 0 ≤ 5 by decide))
  have hp : Meets (p.run (height g) a) (M 0) 3 h :=
    ⟨rfl,le_rfl,by simpa [p,a,amend,Code.run,Run.bind,Run.step,Run.pure]
      using (height_zero g).trans hh⟩
  have hq : Meets (q.run (height g) a) (M 1) 3 h :=
    ⟨rfl,le_rfl,by simpa [q,a,amend,Code.run,Run.bind,Run.step,Run.pure]
      using (height_one g).trans hh⟩
  have hl : Meets (l.run (height g) a) (M α) 3 h := ⟨rfl,show 2 ≤ 3 by decide,Nat.zero_le _⟩
  obtain ⟨f,hf,he⟩ := trial_ok u σ hk hD α hx
    (amend_height hy ((height_zero g).trans hb) (σ i))
  obtain ⟨j,hj,hj'⟩ := trial_ok u σ hk hD α hx
    (amend_height hy ((height_one g).trans hb) (σ i))
  have ht := seq_meets hp hf
  have hu := seq_meets hq hj
  have he' (hn : f ≠ true) (hr₀ : y (σ i) = 0) : False :=
    hn (he.mpr (by rwa [← hr₀,Function.update_eq_self]))
  unfold move moveW
  by_cases e : f = true
  · refine ⟨0,?_,he.mp e,Or.inl rfl,fun _ => rfl⟩
    apply Meets.weaken (cond_meets ht (w' := 3) (b' := h) ?_) (by omega) (by unfold h; omega)
    rw [ite_eq_left e]
    exact hp
  by_cases d : j = true
  · refine ⟨1,?_,hj'.mp d,Or.inr (Or.inl rfl),fun h₀ => (he' e h₀).elim⟩
    apply Meets.weaken (cond_meets ht (w' := 5*w+9) (b' := h) ?_) (by omega) (by unfold h; omega)
    rw [ite_eq_right e]
    apply Meets.weaken (cond_meets hu (w' := 3) (b' := h) ?_) (by omega) (by unfold h; omega)
    rw [ite_eq_left d]
    exact hq
  refine ⟨α,?_,third_ok hr ha i (he.not.mp e) (hj'.not.mp d),
    Or.inr (Or.inr rfl),fun h₀ => (he' e h₀).elim⟩
  apply Meets.weaken (cond_meets ht (w' := 5*w+9) (b' := h) ?_) (by omega) (by unfold h; omega)
  rw [ite_eq_right e]
  apply Meets.weaken (cond_meets hu (w' := 3) (b' := h) ?_) (by omega) (by unfold h; omega)
  rw [ite_eq_right d]
  exact hl

end Rank2.Triple
