import Rank2.Forest.Price

/-!
# Absolute-height proposals
A proposal stores a numeric point and guards, with work and peak
bounds independent of the depth at which the proposal is merged.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Circuit.Job
open Internal Run Code

variable {A B : Wire} {m h b d : ℕ} {J T K : Type} [Field K] [DecidableEq K]
    {a : A K} {y : B K} {g : Gauge K} {x : Fin m → K} {P : Palette m J T K}
    {l : List (Job A m J T)} {j : Job A m J T} {u : Code B A}
    {L : Capacity} {E : Engine d m J} {z : Fin d → K}
    {Z : Code A (Point d)} {X : Code A (Point m)}

def pull (u : Code B A) (j : Job A m J T) : Job B m J T :=
  ⟨j.sites,j.rules,.seq u j.atPoint⟩

def copy (u : Code B A) (l : List (Job A m J T)) := l.map (pull u)

@[simp] theorem length_copy : (copy u l).length = l.length := List.length_map _

@[simp] theorem volume_copy : volume (copy u l) = volume l := by
  simp [copy,volume,pull,Function.comp_def]

@[simp] theorem footprint_copy : footprint (copy u l) = footprint l := by
  induction l <;> simp_all [show ∀ t : Job A m J T, (pull u t).sites = t.sites from fun _ => rfl,
    copy]

@[simp] theorem tests_copy : tests (copy u l) = tests l := by
  induction l <;> simp_all [copy,pull]

def Proposal (g : Gauge K) (h : ℕ) (a : A K) (P : Palette m J T K)
    (x : Fin m → K) (j : Job A m J T) :=
  Runs g j.atPoint a (Offer g h P x j.sites j.rules) (10*m) (3*h+3)

theorem Proposal.pull (hj : Proposal g h a P x j) (he : Meets (u.run (height g) y) a 0 0) :
    Proposal g h y P x (j.pull u) := by
  obtain ⟨z,hz,hv⟩ := hj
  exact ⟨z,(seq_meets he hz).weaken (by omega) (by omega),hv⟩

theorem Proposal.good [Fintype J] (hj : Proposal g h a P x j) (hr : Rated E L)
    (hh : h ≤ L.point) : Good g L a P x j := by
  have hw : 10*m ≤ 10*L.rate := Nat.mul_le_mul_left _ (by have := hr.affordable; omega)
  have hv : 3*h+3 ≤ L.peak := by
    have := hr.point_le
    have := hr.order
    have ht := hr.peak_le
    unfold Capacity.chartH Secant.pairH at ht
    omega
  obtain ⟨y,hy,hu⟩ := hj
  exact ⟨y,hy.weaken hw hv,hu.bounded.mono hh,hu.scope,hu.endpoint⟩

theorem copy_good [Fintype J] (hl : ∀ j ∈ l, Proposal g h a P x j) (hr : Rated E L)
    (hh : h ≤ L.point) (he : Meets (u.run (height g) y) a 0 0) :
    ∀ j ∈ copy u l, Good g L y P x j := by
  intro j hj
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hj
  exact ((hl k hk).pull he).good hr hh

theorem micro {t : ℕ} {r : Micro.Request m J T} (hd : 15 ≤ d)
    (hv : r.Success hd z P) (hz : Cost g Z a z 0 b) (hx : Cost g X a x 0 t)
    (hh : t+b+3 ≤ h) :
    Proposal g h a P x (r.job hd Z X) := by
  have he := Micro.position_ok hd hz hx r.i r.j r.choice
  obtain ⟨S,hS,hg⟩ := hv
  refine ⟨_,he.run.weaken (by omega) (by omega),?_,?_,P.moved S,?_,?_⟩
  · exact fun i => (Micro.position_height hd hz.low hx.low _ _ _ i).trans hh
  · intro i hi
    rw [Pi.add_apply,Micro.supported _ _ _ _ _ i hi,add_zero]
  · exact ⟨S,by rw [add_sub_cancel_left]; exact hS,rfl⟩
  · simpa [Micro.Request.job] using hg

end Rank2.Forest.Circuit.Job
