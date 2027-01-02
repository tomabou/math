import NR15.Tier.YuEcho
import NR15.Root.MdPressed
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Mid
open NR53 NR53.Branched NR53.Branched.UpperFile
open NR53.Front (Pile)
open NR53.Wedge Spin Spin.Deferred Spin.Deferred.Nested Wedge.Recover
open NR53.Phys NR53.Phys.Reader.Collect.Balance NR53.Branched.Rescan.Period
open NR15.Flag Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {δ : ℝ}
  {n h t m j d D i l k : ℕ} {T : ι → ℝ} {M : Mem (Pile F)}
  {s : Fin n → Bool} {r ρ φ : Fin n → Fin n}
  {c : Upper (Fin n)} {π τ χ : Fin n → ℤ}
  {Q : FamilyOut F (Fin n)} {Δ : Set (Fin n)} {W Z : List (Fin n)}
  {A K : Form F (Fin n → F)}
  {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {u y : Ext F (Fin n → F)} {w b : ℤ} {V : Grid F}

open NR15.Tier.Track NR15.Root.Weave NR53.Branched.Restitch
open NR53.Branched.Reduce NR53.Branched.Reduce.Peel
open NR53.Postorder

variable {z : Shelf F} {v ω : Mem Bool}

set_option maxHeartbeats 1600000 in
theorem Shelf.Ok.pressedEcho (e : Shelf.Ok z c r ρ π τ s Q A₀ A)
    (echo : Upper.Kept (Echoing Δ (orderTag n z.old).Known) true 0 c ρ π τ (signs s) Q A₀)
    (picks : ∀ i : Fin n, v i.val = true ↔ i ∈ Δ)
    (singles : ∀ i : Fin n, ω i.val = true ↔ i ∈ W)
    (unique : W.Nodup) (outside : ∀ i ∈ W, i ∉ c.zone) (contained : Δ ⊆ c.zone)
    (wide : Wide n z.old) (ripe : Ripe c) (pair : Refill.Partners c.zone)
    (h₀ : Q w b u y) (a : w+weight τ W = 0)
    (h : vac (A.C (term F W.reverse * u)) ≠ 0) (ch : Chose Δ c.zone A₀ u) :
    ∃ r' φ Z q Q' A₁ C H,
      Upper.Reversal c ρ φ π τ (signs s) A₀ A w b u Z W q Q' A₁ C H ∧
      Shelf.Ok (z.after v ω) c r' φ (twist (Z++W) π) q (switched s (Z++W)) Q' A₁ C ∧
      (∀ i, r (r' i) = r i) ∧ (∀ i ∉ c.hidden, r' i = r i) ∧
      Regraded (orderTag n z.old) (orderTag n (z.after v ω).old) 1 π Δ ∧
      Played (orderTag n (z.after v ω).old) c.zone (twist (Z++W) π) ∧
      Wide n (z.after v ω).old ∧
      Bands.Compact n (z.after v ω).board.2.1 (z.after v ω).old ∧
      Flip.Encodes (z.launch v ω).answer.2.2 (Spin.physical H) (switched s (Z++W)) ∧
      Upper.Kept (EchoingWithin Δ c.hidden (orderTag n (z.after v ω).old).Known)
        true 0 c φ (twist (Z++W) π) q (signs (switched s (Z++W))) Q' A₁ := by
  have w₀ := e.width
  subst n
  obtain ⟨r',φ,Z,q,Q',A₁,C,H,g,k,f,o,record⟩ :=
    (e.wave picks singles unique outside contained).actEcho echo h₀ a h ch
  let d := e.wave picks singles unique outside contained
  let x := z.launch v ω
  have u₀ : Upper.Attached x.job (Equiv.refl (Fin x.width)) true c ρ π τ (signs s) Q A₀ A Δ := d.attached
  have play : Played (orderTag z.width (z.after v ω).old) c.zone (twist (Z++W) π) := by
    refine ⟨x.job,Equiv.refl (Fin x.width),rfl,?_,?_⟩
    · intro i h
      have a : i ∉ W := fun y => outside i y h
      erw [u₀.readable.initial c.zone i h]
      unfold twist
      refine ite_congr (propext ?_) (fun _ => rfl) (fun _ => rfl)
      exact (show i ∈ Z++W ↔ i ∈ Δ from List.mem_append.trans ((or_iff_left a).trans
        ((g.reversal.mask ch i).trans (and_iff_right h)))).symm
    intro o h
    exact shown_upper g.saved.taped (Nat.zero_le _) (by rwa [zero_add,← u₀.length])
  have next : Regraded (orderTag z.width z.old) (orderTag z.width (z.after v ω).old)
      1 π Δ := repriced u₀.readable
  have y := wide_next next wide
  have h : Shelf.Ok (z.after v ω) c r' φ (twist (Z++W) π) q (switched s (Z++W)) Q' A₁ C := by
    exact ⟨k.clear.size,k.tape,k.length,k.uniform,k.display.legal,k.display.cross,k.clear,
      fun _ => congrFun k.fees _,
      k.names,e.virtual,k.fixed,k.labels,k.leaves,k.lasting,
      fun i t => (o _ (fun h => t (c.hidden_subset h))).trans (e.scope i t)⟩
  exact ⟨r',φ,Z,q,Q',A₁,C,H,g.reversal,h,f,o,next,play,y,
    compression h pair (of_played play) y ripe,k.correction,record⟩


end NR15.Root.Mid

