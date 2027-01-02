import NR15.Dawn.Foot

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Dawn

open NR53 NR53.Front Skew Skew.Hubs Wedge Phys
open NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Middle
open NR15.Tide
variable {F : Type} [Field F] [DecidableEq F] {n k l m : ℕ}
  {U H Y : Type} [Fintype U] [Fintype H] {B : Family F (Fin n) U} {A : Hubs B H}
  {P : H → FamilyOut F (Fin n)} {q : Fin n → Y}
  {z z' : Cabinet F} {f : Mem Bool} {i j : Fin n}
  {ι : Type*} {price : ι → ℝ}
open Matrix
variable {X : Type} {τ : Reprice.Task X n} {R T : ℕ} {v v' : Grid F}
  {r : Layer F n} {e : NR53.Repair.Actual.Middle.Segment} {x : Fin n → F}
  {K C D G : Matrix (Fin n) (Fin n) F} {root : Fin n → Fin n}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)}

open Classical
variable {P₀ : H → FamilyOut F (Fin n)} {d : Fin n → ℤ}

set_option maxHeartbeats 1150000 in
theorem complete (p : Dune.Placed q f z A P₀) [Fintype H] (w : Prepared q d z v A P₀ K M (Recording.label τ)) :
    ∃ G N l, Returned τ q d z (sweep (z,v)).1 (sweep (z,v)).2 B.c K G M N ∧ Foot q f z (sweep (z,v)).1 1 G l := by
  have j := Front.walk w.ready
  have e : (sweep (z,v)).1 = conclude z := sweep_fst j le_rfl v
  rw [e]
  have k := w.uncut
  have l : transport (1 : Matrix (Fin n) (Fin n) F) (onChildren q K) = onChildren q K :=
    by simp [transport]
  have r : Rect z v (transport 1 K) := by simpa [transport] using w.matrix
  obtain ⟨G,N,l,c,y,g,m,u,o,b,t,a⟩ := travelled j p w.frame w.apart w.signal (by rw [l];exact k)
    (Pulls.ident M) (show Preserves (1 : Matrix (Fin n) (Fin n) F) (shade n z) (shade n z)
      from internal_id _) (internal_id q) w.partition r le_rfl
  rw [zero_add] at c y
  rw [zero_add] at y
  obtain ⟨lat,unit⟩ := c.control w.apart w.signal
  exact ⟨G,N,l,⟨j.finished.2.2,j.finished.2.1,unit,u,m,g,b,t,
    list_full u w.matrix.1 (w.partition.after j) (walk_depth j w.valid) o,
    lat,y,pair_cost j k w.valid,w.spent j⟩,a⟩

set_option maxHeartbeats 950000 in
theorem ascend_path (g : Mask r f) (w : Eligible r τ e z v R T
    (transport D (transport r.change K)) M (D *ᵥ r.source))
    (d₀ : Internal r.child D) (c : Carries r.price (evalAt n z.1.1.1.2) D)
    (u : Preserves D r.side r.side) :
    let y := out f z v R T e
    ∃ G N path, Settled r τ z y.1 y.2 (transport D (transport r.change K)) G M N ∧
      Carries r.old (evalAt n y.1.1.1.1.2) (G*D*r.change) ∧
        Foot (label r f z) f (lit f z v R T e) (sweep (lit f z v R T e,v)).1 1 G path := by
  obtain ⟨_,_,_,_,_,_,_,b,t⟩ := Dawn.start g w
  obtain ⟨G,N,l,h,o⟩ := complete (place g d₀ w.typed t b) t
  have k := t.safe.1
  have j := t.safe.2 _ h.result
  rw [b] at h
  have a := lift h
  have z₀ := settle w a k (Dawn.safe g w h j)
  exact ⟨G,N,l,z₀,reassemble w.fit d₀ c u a z₀.sides,o⟩



end NR15.Dawn
