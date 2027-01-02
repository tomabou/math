import NR15.Root.MdPeriod
import NR15.Tier.YvEcho
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Pivot
open NR53 NR53.Branched NR53.Branched.UpperFile
open NR53.Front (Pile)
open NR53.Wedge Spin Spin.Deferred Spin.Deferred.Nested Wedge.Recover
open NR53.Phys NR53.Phys.Reader.Collect.Balance NR53.Branched.Rescan.Period
open NR15.Flag Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {δ₀ : ℝ}
  {n h t m j d d₀ i l k : ℕ} {T : ι → ℝ} {N H a b₀ M₀ Q₀ e₀ : ℕ} [NeZero n]
  {s : Fin n → Bool} {r ρ φ : Fin n → Fin n}
  {c : Upper (Fin n)} {π τ χ : Fin n → ℤ}
  {Q : FamilyOut F (Fin n)} {Δ : Set (Fin n)} {W Z : List (Fin n)}
  {A K : Form F (Fin n → F)}
  {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {u y : Ext F (Fin n → F)} {w b : ℤ} {V : Grid F}

open NR15.Tier.Track NR15.Root.Weave NR53.Branched.Restitch
open NR53.Branched.Reduce NR53.Branched.Reduce.Peel
open NR53.Postorder

open NR15.Root.Mid
variable {z : Shelf F} {v ω : Mem Bool}


open NR15.Root.Slice NR15.Root.Mid NR15.Root.Weave NR15.Root.Needles
open NR53.Postorder.Split NR53.Repair.Actual NR53.Wedge.Spin.Deferred.Nested.Cut
variable {D : Postorder.Split.Table} {p₀ : Mem ℕ} {G : Grid F} {Y : List (Fin n)}
  {r₁ : Fin n → Fin n} {Q₁ : FamilyOut F (Fin n)}
  {A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {C B : Form F (Fin n → F)} {q : Fin n → ℤ}

set_option maxHeartbeats 2200000 in
theorem Roll.playEcho (u₀ : Roll n N H a b₀ M₀ z V D p₀ c r ρ π τ s Q A₀ A)
    (echo : Upper.Kept (Echoing Δ (orderTag n z.old).Known) true 0 c ρ π τ (signs s) Q A₀)
    (picks : ∀ i : Fin n, v i.val = true ↔ i ∈ Δ)
    (singles : ∀ i : Fin n, ω i.val = true ↔ i ∈ W)
    (unique : W.Nodup) (outside : ∀ i ∈ W, i ∉ c.zone) (contained : Δ ⊆ c.zone)
    (h₀ : Q w b u y) (s₁ : w+weight τ W = 0)
    (h : vac (A.C (term F W.reverse * u)) ≠ 0) (ch : Chose Δ c.zone A₀ u)
    (cost : Limited (orderTag n z.old) π Δ e₀) :
    ∃ r' φ Z q Q' A₁ C B G t,
      Upper.Reversal c ρ φ π τ (signs s) A₀ A w b u Z W q Q' A₁ C B ∧
      Roll n N H a b₀ M₀ (z.after v ω) G (z.launch v ω).notes (z.launch v ω).mapAt
        c r' φ (twist (Z++W) π) q (switched s (Z++W)) Q' A₁ C ∧
      (∀ i, r (r' i) = r i) ∧ (∀ i ∉ c.hidden, r' i = r i) ∧
      Weave.Shadow s z.old (switched s (Z++W)) (z.after v ω).old ∧
      (∀ i ∉ c.zone, q i = twist W τ i) ∧
      Regraded (orderTag n z.old) (orderTag n (z.after v ω).old) 1 π Δ ∧
      Flip.Encodes t (Spin.physical B) (switched s (Z++W)) ∧
      Upper.Kept (EchoingWithin Δ c.hidden (orderTag n (z.after v ω).old).Known)
        true 0 c φ (twist (Z++W) π) q (signs (switched s (Z++W))) Q' A₁ ∧
      Ordered N H a b₀ M₀ e₀ (Z.length+W.length)
        (call (wheel z V D p₀) N H a M₀ v ω)
        (wheel (z.after v ω) G (z.launch v ω).notes (z.launch v ω).mapAt,t) := by
  have w₀ := u₀.ok.width
  subst n
  have a₀ := u₀.ok
  have c₀ := u₀.tray
  have e := a₀.wave picks singles unique outside contained
  obtain ⟨r',φ,Z,q,Q',A₁,C,B,g,l,f,o,mark⟩ := e.actEcho echo h₀ s₁ h ch
  let x := z.launch v ω
  have scope (i : Fin z.width) (t : i ∉ c.zone) : r' i = i :=
    (o _ (fun h => t (c.hidden_subset h))).trans (a₀.scope i t)
  have b : Shelf.Ok (z.after v ω) c r' φ (twist (Z++W) π) q (switched s (Z++W)) Q' A₁ C :=
    ⟨l.clear.size,l.tape,l.length,l.uniform,l.display.legal,l.display.cross,l.clear,
      fun _ => congrFun l.fees _,l.names,e.virtual,l.fixed,l.labels,l.leaves,l.lasting,scope⟩
  have m := g.reversal.mask ch
  obtain ⟨y,d,c₁⟩ := resolution c₀ e h₀ s₁ h ch l g scope
  have r₀ := c₀.maid a₀.tape a₀.length a₀.lasting
  have r₁ := c₁.maid b.tape b.length b.lasting
  have dep : Deep (big (sort N H a) (Bands.colors z.width z.board.2.1)) c := by
    rw [c₀.tint]
    exact c₀.leaves.deep a₀.lasting a₀.tape
  have val := validate e m g.reversal l c₀.rated
    c₁.rated r₀ r₁ dep c₀.strong.ripe cost
    (Nat.mul_le_mul_right _ c₀.room.hinge) y u₀.lined
  let U := Pivot.first x D p₀ N H a V
  let G := Pivot.last x N H a U
  have k : Z.length+W.length = number x := (e.pivots m g.reversal.nodup).symm
  refine ⟨r',φ,Z,q,Q',A₁,C,B,G,(boards x U).2.2,g.reversal,⟨b,c₁,val.2.1⟩,
    f,o,d,g.outside,repriced e.attached.readable,val.2.2,mark,x,D,p₀,V,U,G,Z,rfl,
    (receipt_eq x U G).symm,k,?_⟩
  rw [k]
  exact val.1


end NR15.Root.Pivot
