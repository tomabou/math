import Rank2.Forest.Still

/-! Include the caller's continuation without giving the program
access to the promised work or height bounds. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Epoch.Still
open Internal Space Meso Meso.Delay Code Run Circuit Station Loop
open scoped Classical

variable {m p c u h d w b i : ℕ} {K : Type} [Field K] [DecidableEq K]
    {C : Mid m K} {R : EntryTable m p K}
    {v : Probe p K} {g : Gauge K} {z : Fin d → K} {x : Fin m → K}
    {f : Rates} {j : Design m 0 p} {Y Z : Memory m p} {T : Assets f d m p}
    {A B : Wire} {P : B K → Prop} {a : A K} {k : Next m p A B}

def peakBound (f : Rates) (j : Design m 0 p) (d c h : ℕ) :=
  wholeH f j d c (max h c) (max h c)

theorem called (hp : Costs b j T) (hs : j.single = true)
    (hr : Station.Ready Y g c h z C R x v)
    (hk : ∀ (Z : Memory m p) (C' : Mid m K) (R' : EntryTable m p K)
      (y : Fin m → K) (v' : Probe p K), Result Y Z g c h C R x C' R' y v' →
      ∃ r, fee b j T Y (some Z) + r ≤ w ∧ Runs g (k Z) (a,C',R',y,v') P r u) :
    Runs g (call Y T j k) (a,z,C,R,x,v) P w (max (peakBound f j d c h) u) := by
  have hd : Dense g (max h c) (0 : Matrix (Fin 0) (Line m) K) C R :=
    ⟨fun i => Fin.elim0 i,hr.core.mono (le_max_left ..),hr.right.mono (le_max_left ..)⟩
  have hb := begin_ok hp hr.alphabet (hr.point.mono (le_max_left h c))
    (le_max_right ..) le_rfl hd hr.old hr.probe
  have hv := (Ref.snd (A := A) (B := Station.Input d m p) g a (z,C,R,x,v)).seq
    (received g z C R x v)
  refine (Runs.after hv.meets ?_).weaken (zero_add _).le (max_eq_right (Nat.zero_le _)).le
  refine Flows.finish hb ?_
  rintro (_|Z) y n ⟨hn,hw⟩
  · obtain ⟨⟨S,hS,hg⟩,_⟩ := hn
    exact (hg (by simp)).elim
  obtain ⟨r,hr,hk⟩ := hk Z _ _ _ _ (result hs hn)
  exact ⟨r,(Nat.add_le_add_right hw _).trans hr,replied (y := y) hk⟩

theorem serves {D ε : ℝ} {Q : Polynomial ℕ}
    (hp : Costs b j T) (hs : j.single = true)
    (hq : ∀ c h, peakBound f j d c h ≤ Q.eval (c+h+m+d))
    (hd : ∀ Z, (fee b j T Y (some Z) : ℝ) ≤ charge D ε Y Z) :
    Serves Y D ε Q k (call Y T j k) := by
  intro K _ _ g c h z C R x v a P w u hr hk
  refine (called (w := w) (u := u) hp hs hr ?_).weaken le_rfl
    (max_le_max (hq c h) le_rfl)
  intro Z C' R' y v' hz
  obtain ⟨r,hw,hk⟩ := hk Z C' R' y v' hz
  have hh : (fee b j T Y (some Z):ℝ) + r ≤ (w:ℝ) := by
    rw [add_comm]
    exact (add_le_add_right (hd Z) _).trans hw
  exact ⟨r,by exact_mod_cast hh,hk⟩

end Rank2.Forest.Epoch.Still

