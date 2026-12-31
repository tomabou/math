import Rank2.Device.Indices.Tape
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace Rank2.Device.Indices.Array
open UniformMM

variable {K : Type} [Field K] [DecidableEq K] {A B : UniformMM.Shape}
  {Y : Yield} {d b a n : ℕ} {x : A.V K} {h : K → ℕ} {t : Tape A Y}

theorem Checked.mono (e : Checked h d b t x) (ha : b ≤ a) : Checked h d a t x :=
  ⟨e.access,e.peak.trans ha,e.out.mono ha⟩

/-- All physical accesses, evaluated integers and the returned object
of a finite array program fit at these bounds. No specification or
structural regularity of the source tape is required. -/
theorem check (h : K → ℕ) (p : Tape A Y) (hw : p.size ≤ d) (hx : Live d b A x) :
    Checked h d (budget p b) p x := by
  induction p generalizing b with
  | arg => exact ⟨Nat.zero_le _,Nat.zero_le _,hx⟩
  | fst => exact ⟨Nat.zero_le _,Nat.zero_le _,hx.1⟩
  | snd => exact ⟨Nat.zero_le _,Nat.zero_le _,hx.2⟩
  | seq p q u v =>
    rw [Tape.size] at hw
    have r := u (by omega) hx
    have s := v (by omega) r.out.clear
    exact ⟨max_le r.access s.access,max_le_max r.peak s.peak,s.out.mono (le_max_right ..)⟩
  | keep p q u v =>
    rw [Tape.size] at hw
    have r := u (by omega) hx
    have s := v (x:=(x,(p.exec h x).val)) (b:=budget p b) (by omega)
      ⟨hx.mono (budget_ge p b),r.out⟩
    exact ⟨max_le r.access s.access,max_le (r.peak.trans (budget_ge q _)) s.peak,s.out⟩
  | pair p q u v =>
    rw [Tape.size] at hw
    have r := u (by omega) hx
    have s := v (by omega) hx
    exact ⟨max_le r.access s.access,max_le_max r.peak s.peak,r.out.mono (le_max_left ..),
      s.out.mono (le_max_right ..)⟩
  | zero | one | flag => exact ⟨Nat.zero_le _,Nat.zero_le _,trivial⟩
  | number n => exact ⟨Nat.zero_le _,le_max_right ..,le_max_right ..⟩
  | plus p q u v =>
    rw [Tape.size] at hw
    have r := u (by omega) hx
    have s := v (by omega) hx
    have hu : ((p.exec h x).val+(q.exec h x).val).size ≤ max (budget p b) (budget q b)+1 :=
      (add_size _ _).trans (Nat.add_le_add_right (max_le_max r.out s.out) _)
    exact ⟨max_le r.access s.access,max_le hu
      ((max_le_max r.peak s.peak).trans (Nat.le_succ _)),hu⟩
  | minus p q u v =>
    rw [Tape.size] at hw
    have r := u (by omega) hx
    have s := v (by omega) hx
    have hu : ((p.exec h x).val-(q.exec h x).val).size ≤ max (budget p b) (budget q b) :=
      (Nat.size_le_size (Nat.sub_le _ _)).trans
        ((show (p.exec h x).val.size ≤ budget p b from r.out).trans (le_max_left ..))
    exact ⟨max_le r.access s.access,max_le hu (max_le_max r.peak s.peak),hu⟩
  | le p q u v | op _ p q u v =>
    rw [Tape.size] at hw
    have r := u (by omega) hx
    have s := v (by omega) hx
    exact ⟨max_le r.access s.access,max_le_max r.peak s.peak,trivial⟩
  | isZero p u =>
    rw [Tape.size] at hw
    have r := u (by omega) hx
    exact ⟨r.access,r.peak,trivial⟩
  | cond p q r u v w =>
    rw [Tape.size] at hw
    have a := u (by omega) hx
    have l := v (by omega) hx
    have t := w (by omega) hx
    refine ⟨max_le a.access (max_le l.access t.access),max_le_max a.peak
      (max_le_max l.peak t.peak),?_⟩
    rw [Tape.exec,budget]
    simp only [Run.bind]
    split
    · exact l.out.mono ((le_max_left ..).trans (le_max_right ..))
    · exact t.out.mono ((le_max_right ..).trans (le_max_right ..))
  | fetch p i u =>
    rw [Tape.size] at hw
    have r := u (by omega) hx
    exact ⟨max_le r.out.1 r.access,r.peak,r.out.2 i⟩
  | nil => exact ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,fun i => Fin.elim0 i⟩
  | snoc p q u v =>
    have ht := (rows_le (Tape.snoc p q)).trans hw
    rw [Tape.size] at hw
    have r := u (by omega) hx
    have s := v (by omega) hx
    exact ⟨max_le ht (max_le r.access s.access),max_le_max r.peak s.peak,
      (s.out.mono (le_max_right ..)).push (r.out.mono (le_max_left ..)) ht⟩
  | tab p u =>
    rw [Tape.size] at hw
    have r := u (by omega) hx
    exact ⟨r.access,r.peak,r.out⟩

theorem emitted (h : K → ℕ) (p : Emission A Y) (hx : Live d b A x)
    (hd : p.work ≤ d) :
    Checked h d (budget p.tape b) p.tape x :=
  check h _ (p.covered.trans hd) hx

end Rank2.Device.Indices.Array
