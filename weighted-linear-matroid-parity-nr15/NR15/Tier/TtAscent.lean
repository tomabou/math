import NR15.Tier.TsJournal
import NR15.Tier.XbWalk
import NR15.Flag.LeafLayered
import NR53.InitLabPeriodArrangedSource

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Middle.Veil
open Matrix Finset Skew Skew.Hubs Front Wedge Phys Classical Branched.Rescan.Period
variable {F U H Y : Type} [Field F] {n : ℕ} [Fintype U]
  {B : Family F (Fin n) U} {A : Hubs B H} {E : A.Resolution}
  {q : Fin n → Y} {K D : Matrix (Fin n) (Fin n) F}
  {x : Fin n → F} {t : U → F} {i j : Fin n} {k : H}
variable [DecidableEq F] {P₀ : H → FamilyOut F (Fin n)}
  {z z' : Cabinet F} {d P Q : Fin n → ℤ} {u α : ℤ}
  {J G : Matrix (Fin n) (Fin n) F} {root : Fin n → Fin n} {color : Fin n → Bool}
  {M N W : (Fin n → F) →ₗ[F] (Fin n → F)}
variable {h h' : Fin n → Pile F} {l : Fin n → Fin n} {s p f : Fin n → ℤ}
  {C : Matrix (Fin n) (Fin n) F} {L : Set (Fin n)} {y : Fin n → Fin n → F}
variable {a R T : ℕ} {v v' : Grid F}
variable {c : Fin n → Bool} {β : Fin n → F} {g : Fin n → Fin n} {b : Bool}

open Phys.Bands Branched.Rescan
variable {δ δ' f₀ f₁ : Fin n → ℕ} {x₀ x₁ : Pencil F} {S : Outline F n}

variable {r : Layer F n} {e : Segment} {τ : Account n} {k₀ : ℕ}
open NR15.Watch

theorem Release.Usage.walk (q : Release.Usage n k₀ z)
    (w : Front.Walk A z P₀ z') : Release.Usage n (k₀+1) z' := by
  refine ⟨?_,?_⟩
  · intro i
    have h := (w.height i).trans (add_le_add (q.depth i) le_rfl)
    exact h.trans_eq (by ring)
  exact w.runs_bound.trans ((add_le_add q.runs le_rfl).trans_eq (by ring))

theorem tier_source [NeZero n]
    (w : StageAt τ (fun _ => (0:Fin n)) z v J M)
    (len : (Repair.printed z).1 = (n,a))
    (ord : Layered n z)
    (sum : Sums (piles n z)) :
    Observed.Source n a z := by
  have r := Release.rootbook w
  obtain ⟨P,u⟩ := r.shelfFamily
  have q := Middle.shown (congrArg Prod.fst len) w.typed
  refine ⟨len,Branched.live_shelves (L:=Set.univ) (T:=P) r.view r.valid
    (fun _ => Iff.rfl) (fun _ a => (a trivial).elim) q (fun _ y => u _ y.2) sum,Set.univ,?_⟩
  refine tier_trace (T:=P) (a:=currentPin n z) (L:=Set.univ) r.valid (fun _ => Iff.rfl)
    (fun _ a => (a trivial).elim) r.fixed q (fun _ h => u _ h.2) ?_
  intro k y
  have h := ord k
  rw [y.2] at h
  have b : Hubs.side (small n z.1.1.1.1.1.2) = Branched.rowBits n a := by
    have t : z.1.1.1.1.1.2 = a := congrArg Prod.snd len
    ext i
    simp [Hubs.side,small,Branched.rowBits,t]
  rw [b] at h
  exact h

def LayerOrder (c : Fin n → Bool) (g : Fin n → Fin n) (h : Fin n → Pile F) :=
  ∀ i, g i = i → Tier 0 c h {k | g k = i} i

theorem order_after (d₀ : Division r h h') (a : LayerOrder c r.top h) :
    LayerOrder c r.child h' := by
  intro i f
  rcases d₀.rule _ (r.anchored i) with t|⟨_,_,_,t⟩
  · have u : r.top i = i := (t.center rfl f).symm
    rw [u] at t
    rw [t.cell u]
    exact (a i u).change (fun k e => .inl (by rw [t.pile _ e]))
  rw [t.cell rfl f]
  have q := t.center rfl f
  have l₀ := a (r.top i) (r.anchored i)
  exact (l₀.at_child t.branch.points t.branch.info q).1.change
    (fun k u => .inr (t.popped (t.branch.info.subset _ q u)))

structure Ascent (n k : ℕ) (z y : Cabinet F) (d : Fin n → ℕ) : Prop where
  usage : ∀ r : ℕ, Release.Usage n r z → Release.Usage n (r+k) y
  sums : Sums (piles n z) → Sums (piles n y)
  layered : Layered n z → Layered n y
  paths : ∀ i, Paths n z y i (d i)
  reserve : ∀ i, Reserved i z y (d i)

theorem Ascent.start (n : ℕ) (z : Cabinet F) : Ascent n 0 z z (fun _ => 0) :=
  ⟨fun _ h => h,id,id,fun _ => Paths.refl ..,fun _ => by simp [Reserved,Reserve]⟩

theorem Ascent.chain {y : Cabinet F} {k b : ℕ} {a d : Fin n → ℕ}
    (u : Ascent n k z y a) (w : Ascent n b y z' d) :
    Ascent n (k+b) z z' (fun i => a i + d i) := by
  refine ⟨fun r t => by rw [← Nat.add_assoc];exact w.usage _ (u.usage _ t),
    w.sums ∘ u.sums,w.layered ∘ u.layered,fun i => ?_,fun i => ?_⟩
  · rw [Nat.cast_add]
    exact (u.paths i).trans (w.paths i)
  rw [Nat.cast_add]
  exact Reserve.trans (u.reserve i) (w.reserve i)

set_option maxHeartbeats 780000 in
theorem PrimedAt.ascent (w : PrimedAt r τ e z v R T K M x) :
    Ascent n 1 z (climbUp (z,v) R T e).1 r.hours := by
  have res : ∀ i, Reserved i z (climbUp (z,v) R T e).1 (r.hours i) := by
    obtain ⟨G,N,y,k,j⟩ := w.returned
    exact (settle w y k j).offset
  obtain ⟨_,_,_,_,_,_,_,_,b⟩ := w.primed
  have j := Front.walk b.ready
  let t := turn z v R T e
  change Ascent n 1 z (unturn (sweep (t,v)).1 T e) _
  have a : (sweep (t,v)).1 = conclude t := sweep_fst j le_rfl v
  change ∀ i, Reserved i z (unturn (sweep (t,v)).1 T e) (r.hours i) at res
  rw [a] at res ⊢
  refine ⟨?_,fun s => j.sums s,?_,?_,res⟩
  · intro k a
    have h := Release.Usage.walk (z:=t) (k₀:=k) ⟨a.depth,a.runs⟩ j
    exact ⟨h.depth,h.runs⟩
  · intro o
    have h := Layered.walk (x:=t) o j
    exact h
  intro i
  have before : Paths n z t i 0 :=
    paths_recode (fun _ => Retained.refl ..)
      (fun _ => rfl) (fun _ => rfl) (fun _ => ⟨le_rfl,fun _ _ => rfl⟩)
  have after (z : Cabinet F) : Paths n z (unturn z T e) i 0 :=
    paths_recode (fun _ => Retained.refl ..)
      (fun _ => rfl) (fun _ => rfl) (fun _ => ⟨le_rfl,fun _ _ => rfl⟩)
  have t' := (before.trans (paths_walk j b.frame b.apart b.signal i b.valid)).trans (after _)
  have m := b.late i
  have f := b.early i
  have h := w.early i
  have len : leftTime (turn z v R T e) = T := rfl
  rw [len] at t'
  unfold Layer.delay at t'
  convert t' using 1
  omega

end NR53.Repair.Actual.Middle.Veil
