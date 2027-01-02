import NR53.InitLabStartInterface

/-! Recover the exact number of entries carried by the first queue. This cardinality is charged at the logarithmic inspection rate, while the cost of producing it is charged only once. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys.Uncut.Timeline.Track.Incremental
open Finset Front Front.Look Front.Look.ScanEnv Front.Look.ScanEnv.Initial
open Skew Skew.Hubs Wedge Reserve Reserve.Strand Front.Archive.Wide
variable {F X : Type} [Field F] [DecidableEq F]
  {a : Track F} {I : Type*} {T : I → ℝ} {n k i j N : ℕ}
  {s : Front.Archive.Wide.Seed F} {x : Cabinet F}
  {U H : Type} [Fintype U] {D : Family F (Fin a.wide) U}
  {R : Hubs D H} {P : H → FamilyOut F (Fin a.wide)}
  {w : Look R a.start P} {A : PriceIndex} {v : Continuation F}

set_option maxHeartbeats 1700000 in
theorem measured_batch (F : Type) [Field F] [DecidableEq F] (p : Scanner F)
    (g : Initial.Recorder F) (r : Rates.Program F) :
    ∃ (b : Code F (Width.Input F) (StartOut F)) (C : ℕ),
      ∀ {a : Track F} {s : Front.Archive.Wide.Seed F} {N : ℕ} {U H : Type} [Fintype U]
      {D : Family F (Fin a.wide) U} {R : Hubs D H} {P : H → FamilyOut F (Fin a.wide)}
      (w : Look R a.start P), Exposed a → a.cols ≤ N → Cruise.initialMass a ≤ 10*N →
      Primitive s a.wide (thin a.start).2 → Archive.Wide.capacity s ≤ 10000*N*a.high →
      let t := b.run (a.launch,s)
      Started p g w s t.1 t.2 (C*startWork a N) ∧ t.1.2.1.1.1.2.2.1 = a.wide := by
  obtain ⟨j,A,m⟩ := Width.exposed F p
  obtain ⟨k,K,l⟩ := key_program F
  obtain ⟨u,C,b⟩ := aux_program F
  refine ⟨startCode j k u g r,startFactor A K r.C C g.C,?_⟩
  intro a s N U H _ D R P w h c f i d
  obtain ⟨_,z,S,t,o,y⟩ := m w h c f i d
  let v := (j.run (a.launch,s)).1.2.2
  let α := scopeOf v
  let β := launchShears a.wide (contact a.start)
  let q := (g.first.run (a.wide,(thin a.start).2,α,β.1)).1
  have a₀ := Width.within h.toSound c f
  have a₁ : CountsFor w α := t.counts
  have a₂ : ShearsFor w β := launch_shears w
  obtain ⟨b₀,b₁⟩ := b h α
  obtain ⟨k₀,k₁⟩ := l a.wide s a.start i
  obtain ⟨r₀,r₁,r₂⟩ := r.launched h.toSound c f rfl a₁
  obtain ⟨g₀,g₁⟩ := g.launched a₀ a₁ a₂.1
  have z₀ : (j.run (a.launch,s)).1.2.1 = startScheme a := z
  have k' : (k.run (s.1.1,a.launch.2.1)).1 = preparedKeys s a.start := k₀
  dsimp only [α,v] at b₀ r₁
  simp only [startCode_run,k',r₀,batchParts,firstTouch,z₀,b₀,r₁]
  refine ⟨?_,rfl⟩
  refine ⟨v,β,serial a.wide,q,standby F a.wide α.1.1,
    inputRowAt a.wide a.start.1.1.1.1.2.2.2,S,rfl,t,o,a₂,launch_marked w,g₀,
    standby_ok a₁.1,rfl,?_⟩
  exact batch_charge a₀ d y k₁ r₂ b₁ g₁ (launch_edit_size a₂)

end NR53.Phys.Uncut.Timeline.Track.Incremental
