import FastLDMI.Window.Recode.Join

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Gliding
open Polar Arbor Motion
noncomputable section
namespace Recode
open Tier (Book Bin Cache)
open Tier.Sectional (Closed)
open Conform Canopy Patch Transit
open MM (Result)
open Arms.Dag (steps)

open Distance Numeric Numeric.Dispatch Ferry

variable {V U E K : Type} [Fintype V] [Fintype U] [Fintype E]
  [DecidableEq V] [DecidableEq U] [DecidableEq E] [Field K]
  {C : V → Prop} {D : U → Prop} {e : U → V} {g : V → U} {j : E → U}
  {P : Input V K} {Q : Input U K} {L M R J : Matrix V V K} {h i : V}
  {f : V → K} {q : V → ℤ} {l : ℤ} {b : Bed V K} {x : Store V K}
  {a : V → Twig V K} {t : Twig V K} {n : ℕ}

open Tier.Sectional
variable {A B : Matrix U U K} {T : Matrix V V K} {k : V}

variable {y z : Store V K} {N : Matrix V V K} {H : V → Prop}

variable {s : Finset U} {r : U → ℤ} {y₀ : Store U K}

theorem Zone.price (d : Zone C e g) (w : ∀ i, C i → C (P.mate i))
    (h : Arbor.Equality (portion e g P) r s) (b : ∀ i ∈ s, q (e i) = r i) :
    Arbor.Equality P q (s.image e) := by
  obtain ⟨J,u,k,n⟩ := h
  refine ⟨J.image e,?_,?_,?_⟩
  · intro j p
    obtain ⟨i,v,rfl⟩ := mem_image.mp p
    obtain ⟨j,a,z,t⟩ := u _ v
    change j = g (P.mate (e i)) at z
    exact ⟨e j,mem_image_of_mem _ a,
      (congrArg e z).trans (d.back _ (w _ (d.mem i))),fun h => t (d.inj h)⟩
  · rw [←Finset.image_symmDiff _ _ d.inj]
    exact (reg_image (A:=(portion e g P).mat) d.inj (fun _ _ _ _ => rfl)).mpr k
  rw [cost,cost,sum_image d.inj.injOn,sum_image d.inj.injOn,sum_congr rfl b]
  exact n

theorem Zone.liftPrice (d : Zone C e g) (w : ∀ i, C i → C (P.mate i))
    (sk : Alt P.mat) (h : Forest (portion e g P) All y₀ A)
    (b : Singles (portion e g P) s)
    (k : ¬Stopped y₀.m (tight y₀.q y₀.B) s) :
    ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧
      ∀ q : V → ℤ, q (e i) = y₀.q i → q (e j) = y₀.q j →
      Arbor.Equality P q {e i,e j} := by
  obtain ⟨i,p⟩ := not_forall.mp k
  have a : Alt (portion e g P).mat := ⟨fun i => sk.diag (e i),fun i j => sk.skew (e i) (e j)⟩
  obtain ⟨v,j,z,t,u⟩ := (h.toSurface.pivotable b a i).mp (not_not.mp p)
  refine ⟨i,v,j,z,t,fun q l r => ?_⟩
  have m : ({i,j} : Finset U).image e = {e i,e j} := by simp
  rw [←m]
  apply d.price w u
  exact fun k h => by rcases mem_insert.mp h with rfl|u;exact l;rw [mem_singleton.mp u];exact r

theorem Welded.seal (w : Welded C x y z T) (s : Sealed C x) (u : Ready P C n y M) :
    Sealed C z := by
  intro i
  by_cases h : C i
  · rw [(w.inside _ h).1]
    exact iff_of_true (u.forest.internal h) h
  rw [(w.outside _ h).1,s i]

theorem Welded.shift {S : Finset V} {m : ℕ} (w : Welded (· ∈ S) x y z T)
    (s : Sealed (· ∈ S) x) (u : Ready P (· ∈ S) m y M)
    (b : S.card ≤ n) :
    Meter.Shift univ (Meter.top n univ x) (Meter.top n univ z) 0 := by
  intro i _ j _
  have t := w.seal s u
  rw [add_zero]
  by_cases a : i ∈ S
  · apply le_trans _ (Stability.joint_nonneg _ _ _)
    have p : Meter.group univ z.m (z.m i) ⊆ S :=
      fun j h => t.part.2 i j trivial trivial (mem_filter.mp h).2.symm a
    have k := not_lt_of_ge ((Finset.card_le_card p).trans b)
    unfold Meter.top Stability.joint
    dsimp only
    split
    · cases z.nodes (z.m i) <;> simp [Meter.prune,Stability.depth,k]
    exact le_rfl
  have e₀ (k : V) : z.m k = z.m i ↔ x.m k = x.m i := by
    by_cases r : k ∈ S
    · exact iff_of_false (fun b => a (t.part.2 k i trivial trivial b r))
        (fun b => a (s.part.2 k i trivial trivial b r))
    rw [(w.outside _ r).1,(w.outside _ a).1]
  have g : Meter.group univ z.m (z.m i) = Meter.group univ x.m (x.m i) := by
    ext k; simp only [Meter.group,mem_filter,e₀]
  have j₀ : z.m i = z.m j ↔ x.m i = x.m j := eq_comm.trans ((e₀ j).trans eq_comm)
  unfold Meter.top Stability.joint
  dsimp only
  simp only [g,j₀]
  simp only [(w.outside _ a).1,(w.outside _ (mt (s i).mp a)).2.2,le_refl]

end Recode

end
end FastLDMI.Gliding
