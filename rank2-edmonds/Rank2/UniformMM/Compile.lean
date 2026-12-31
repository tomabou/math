import Rank2.UniformMM.Clock
import Rank2.UniformMM.Direct

/-! Compile from the same fixed data for every scale and every set of
three actual dimensions, including zero dimensions. -/
set_option autoImplicit false
namespace Rank2.UniformMM
open MM.Formula Emission

def Config.recursive (C : Config) (n h w q : ℕ) : Product h w q :=
  let t := clock C.d n
  let E := tower C.rules t.val
  (wrap h w q E).charge (t.work + 8)

def Config.build (C : Config) (n h w q : ℕ) : Product h w q :=
  dispatch h w q (fun _ => C.recursive n h w q)

variable {d n i j k r L h w q : ℕ} {F : MM.Formula i j k r}

def config (d : ℕ) (F : MM.Formula i j k r) : Config := ⟨d,i,j,k,r,freeze F⟩

def buildC (d i j k r L : ℕ) := towerC i j k r L + 81 + (3*d+6) + 8

def totalC (d i j k r L : ℕ) := buildC d i j k r L + (constant i j k r L+24)

/-- Work for the emitted circuit. -/
theorem compiled_valid (hf : F.Bounded L) (ha : Areas i j k r)
    (hu : h ≤ i^(clock d n).val) (hv : w ≤ j^(clock d n).val)
    (hs : q ≤ k^(clock d n).val) :
    let t := (clock d n).val
    MM.Valid ((config d F).recursive n h w q).code
      ((constant i j k r L + 24)*(t+1)*r^t) (t*extra i j k r L) := by
  let t := (clock d n).val
  obtain ⟨a,b,c⟩ := dims (freeze F) t
  have p := wrap_valid (tower_valid hf ha t) (hu.trans a.ge) (hv.trans b.ge) (hs.trans c.ge)
  apply p.weaken _ le_rfl
  rw [a,b,c]
  have hn := side_le (t := t) ha.jPos ha.ij
  have hq := side_le (t := t) ha.jPos ha.kj
  have h₁ := MM.matCost_le (area_le ha.ik) hn
  have h₂ := MM.matCost_le (area_le ha.kj) hq
  have h₃ := MM.matCost_le ((Nat.mul_le_mul hu hv).trans (area_le ha.ij)) (hu.trans hn)
  calc
    _ ≤ 8*r^t + 8*r^t + constant i j k r L * (t+1)*r^t + 8*r^t :=
      Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add h₁ h₂) _) h₃
    _ ≤ _ + 24*t*r^t := Nat.le_add_right _ _
    _ = (constant i j k r L + 24)*(t+1)*r^t := by ring

/-- Construction is also charged, using the bill returned with the tape. -/
theorem compiled_work (hf : F.Bounded L) (ha : Areas i j k r)
    (hu : h ≤ i^(clock d n).val) (hv : w ≤ j^(clock d n).val) :
    let t := (clock d n).val
    ((config d F).recursive n h w q).work ≤ buildC d i j k r L * (t+1)*r^t := by
  let t := (clock d n).val
  let E := tower (freeze F) t
  let C := towerC i j k r L
  obtain ⟨a,b,c⟩ := dims (freeze F) t
  have hn := side_le (t := t) ha.jPos ha.ij
  have ht := Nat.one_le_pow t r ha.rPos
  have hp := wrap_work (q := q) E (t := r^t)
    (by unfold E; rw [a,c]; exact area_le ha.ik)
    (by unfold E; rw [c,b]; exact area_le ha.kj)
    ((Nat.mul_le_mul hu hv).trans (area_le ha.ij))
    (by unfold E; rw [a]; exact hn)
    (by unfold E; rw [c]; exact side_le ha.jPos ha.kj) (hu.trans hn) ht
  have hc : (clock d n).work ≤ (3*d+6)*(t+1) := grow_work .. 
  have hR : 1 ≤ (t+1)*r^t := Nat.mul_pos (Nat.succ_pos _) ht
  calc
    _ ≤ (C*(t+1)*r^t + 81*r^t) + ((3*d+6)*(t+1) + 8) :=
      Nat.add_le_add (hp.trans (Nat.add_le_add_right (tower_work hf ha t) _))
        (Nat.add_le_add_right hc _)
    _ ≤ (C*(t+1)*r^t + 81*((t+1)*r^t)) + ((3*d+6)*(t+1)*r^t + 8*((t+1)*r^t)) :=
      Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left _
        (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))) _)
        (Nat.add_le_add (Nat.le_mul_of_pos_right _ ht) (Nat.le_mul_of_pos_right _ hR))
    _ = (C+81+(3*d+6)+8)*(t+1)*r^t := by ring

theorem recursive_compiled (hf : F.Bounded L) (ha : Areas i j k r)
    (hu : h ≤ i^(clock d n).val) (hv : w ≤ j^(clock d n).val)
    (hs : q ≤ k^(clock d n).val) :
    let t := (clock d n).val
    let p := (config d F).recursive n h w q
    ∃ u, MM.Valid p.code u (t*extra i j k r L) ∧
      p.work + u ≤ totalC d i j k r L * (t+1)*r^t := by
  refine ⟨_,compiled_valid hf ha hu hv hs,?_⟩
  exact (Nat.add_le_add (compiled_work hf ha hu hv) (le_refl _)).trans
    (le_of_eq (by unfold totalC; ring))

theorem compiled (hf : F.Bounded L) (ha : Areas i j k r)
    (hu : h ≤ i^(clock d n).val) (hv : w ≤ j^(clock d n).val)
    (hs : q ≤ k^(clock d n).val) :
    let t := (clock d n).val
    let p := (config d F).build n h w q
    ∃ u, MM.Valid p.code u (t*extra i j k r L + cutoff) ∧
      p.work + u ≤ (totalC d i j k r L + reserve) * (t+1)*r^t := by
  let t := (clock d n).val
  obtain ⟨u,hm,hh⟩ := recursive_compiled hf ha hu hv hs
  obtain ⟨v,hv,hw⟩ := dispatch_valid (big:=fun _ => (config d F).recursive n h w q) hm
  refine ⟨v,hv,hw.trans ?_⟩
  have h₁ : 1 ≤ (t+1)*r^t := Nat.mul_pos (Nat.succ_pos _) (Nat.one_le_pow _ _ ha.rPos)
  apply (Nat.add_le_add hh (Nat.le_mul_of_pos_right reserve h₁)).trans
  dsimp only [t]
  exact le_of_eq (by ring)

end Rank2.UniformMM
