import Rank2.Forest.Proposal

/-! Build and merge all initial proposals, then preserve the full
old list. This also replaces any trial offsets by alphabet values. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Retry
open Internal Circuit Secant Component Run Code Charge Job

variable {A : Wire} {m n s w d h U R : ℕ} {J T K H : Type}
    [Field K] [DecidableEq K] {a : A K} {g : Gauge K}
    {x : Fin m → K} {cost bill : ℕ → ℕ} {L : Capacity}
    {P : Palette m J T K} {E : Engine d m J}
    {q : Depot A m J T} {F : Atlas m H} {c : J} {W : Support m}
    {z : Fin d → K} {l : List (Test (Key m J T))} {Z : Code A (Point d)}
    {jobs : List (Job A m J T)}
    [Fintype J]

def seed (H : Type) (W : Support m) : Deck m H := ⟨W,[]⟩

structure Opening (F : Atlas m H) (g : Gauge K) (h : ℕ) (P : Palette m J T K)
    (x : Fin m → K) (l : List (Test (Key m J T))) (s n U : ℕ)
    (a : A K) (jobs : List (Job A m J T)) : Prop where
  clear : Clear P.read l
  active : Inside (footprint jobs) F.active
  scale : volume jobs ≤ s
  length : jobs.length ≤ 2^n
  limit : volume jobs ≤ U
  proposals : ∀ j ∈ jobs, Proposal g h a P x j

def launch (E : Engine d m J) (n U : ℕ) (Z : Code A (Point d))
    (q : Depot A m J T) (l : List (Test (Key m J T))) (jobs : List (Job A m J T)) :
    Code A (Point m) :=
  let W := footprint jobs
  let u := q.openAt W
  let j := Job.copy (.fst : Code (Both A (Strips m (count W) J)) A) jobs
  have hin : Inside (footprint j) W := by
    simp only [j,footprint_copy]
    exact Inside.refl W
  .keep (q.showAt W)
    (Desk.fold E (.seq .fst Z) W U u l (tests jobs) u.center
      (pile E (.seq .fst Z) n j (u.narrow hin)))

theorem launch_ok (hE : Rated E L) (hL : Limits L h)
    (ht : Tariff m s L cost w) (hq : Stock g L (n+2) q a P x cost)
    (hz : Alphabet g L Z a z) (hx : Stage.Bounded g h x)
    (ho : Opening F g h P x l s n U a jobs) (hU : U = L.length)
    (hw : weight l + 653*m ≤ U) (c : J) :
    Runs g (launch E n U Z q l jobs) a
      (Current F c g h z P x (footprint jobs) (l ++ tests jobs) s (seed H (footprint jobs)))
      (roundW n w) L.peak := by
  let B := footprint jobs
  let V := Strips m (count B) J
  let t := strips P (points B)
  let j := Job.copy (.fst : Code (Both A V) A) jobs
  have hd := hq.loaded B
  have hz' := hz.before (D := V) t
  have hf := volume_bound jobs
  have hi := ho.limit
  have hs := ho.scale
  have hB : count B ≤ s := by unfold B; omega
  have hsz := ht.size _ (count_le B) (by omega)
  have he : Inside (footprint j) B := by
    simp only [j,footprint_copy]; exact Inside.refl B
  have hv : volume j = volume jobs := volume_copy
  have hpoint : h ≤ L.point := by have := hL.room; omega
  have hj := pile_ok (l := j) (n := n) (hd.narrow he) hE hz'
    (he.count_le.trans hsz) (by omega) (by simpa [j] using ho.length)
    (copy_good ho.proposals hE hpoint ⟨rfl,le_rfl,le_rfl⟩)
  have hj' := hj.change (Q := Offer g L.point P x B (tests jobs)) fun _ u =>
    by rw [←show tests j = tests jobs from tests_copy]; exact u.mono he
  have hc : Runs g (q.openAt B).center (a,t) (Offer g L.point P x B l) 0 L.peak :=
    ⟨x,hd.desk.center.run.weaken le_rfl hE.height_le,Offer.origin hd.point _ ho.clear⟩
  have hu : count B ≤ U := by unfold B; omega
  have hm := hd.fold hE hz' hsz hu hU.le (by omega) (by omega) hc hj'
  have hw₀ := (hq.ready.get B).weaken (ht.desk _ hsz) hE.height_le
  have hb := ht.merge_le (U := U) (show count B ≤ 3*s by omega)
  have hv' : work L n (volume j) ≤ 14*(n+1)*w := by
    have hh := (Nat.mul_le_mul_right L.rate (show volume j ≤ s+1 by omega)).trans ht.rate
    rw [Job.work,Nat.mul_assoc _ (volume j)]
    exact Nat.mul_le_mul_left _ hh
  have hl : 14*(n+1)*w ≤ 36000*(n+n+1)*w := Nat.mul_le_mul_right _ (by omega)
  refine (Runs.after hw₀ (hm.change ?_)).weaken (by unfold roundW growW; omega) (by omega)
  intro y hu
  have hf' := Chosen.bounded hu.1.scope hu.2 (show Stage.Bounded g h z from
    fun i => (hz.grid.2 i).trans hL.low) hx
  rw [max_self] at hf'
  refine ⟨⟨ho.active,Inside.refl _,?_,by simp [seed]⟩,
    ⟨hf',hu.1.scope,?_⟩,hu.2⟩
  · simpa [Deck.mass,seed] using hB
  · simpa [Deck.rules,seed] using hu.1.endpoint

end Rank2.Forest.Retry
