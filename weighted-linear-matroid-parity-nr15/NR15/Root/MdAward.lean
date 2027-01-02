import NR15.Root.MdPins
import NR15.Root.MdCopies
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

open NR53.Wedge.Spin.Deferred.Ledger.Masks
open NR53.Branched.Refill NR53.Branched.Restitch NR53.Postorder.Split
variable {z : Shelf F} {q : Fin n → ℤ} {t₀ : Script} {x₀ y₀ : Grid F}
  {b₀ : Flip.Board F} {i₀ : Refill.Repoint.Input} {H : Form F (Fin n → F)} {grades : ℕ → ℤ}

/-- The thaw writes two boards, the shared price vector and the new pin directory. -/
def renewed (u : Refill.Repoint.Input) (b : Flip.Board F) (s : Script)
    (t : Replace.Packet F) : Shelf F :=
  (((prune u b false,s.prices),t),Refill.Repoint.labels u,u.2.2.1)

theorem Shelf.Ok.chain (g : Shelf.Ok z c r φ π q s Q A₀ A)
    (pair : Partners c.zone)
    (b : Upper.Kept (WrittenAt (t₀.session n x₀)) true 0 c φ π q (signs s) Q A₀)
    (eq : z.old = t₀.refreshed n x₀)
    (d₁ : t₀.width = n)
    (fees : ∀ i : Fin n, t₀.prices i.val = π i)
    (good : Correct t₀.1)
    (m : Marks (t₀.session n x₀) grades 0 c.nodes c.zone (signs s))
    (u : t₀.Regular (signs s) grades) : t₀.Chains n x₀ := by
  have h := g.width
  cases h
  exact g.steady pair b eq d₁ fees good m u

theorem issued
    (sp : Spine c r ρ π χ)
    (scope : ∀ i ∉ c.zone, r i = i)
    (inp : Refill.Repoint.InputOK i₀ r c Z)
    (ch : c.Changed ρ φ Z)
    (pair : Partners c.zone)
    (u : c.uniform (twist Z χ))
    (color : signs s = twist Z χ)
    (view : Upper.Display true c φ (twist Z π) q (twist Z χ) Q A₀ A)
    (res : Upper.Residue c (twist Z π) (twist Z χ) H)
    (eq : K = H.plus (forestForm A A₀)) (form : Flip.Encodes b₀ (Spin.physical K) s)
    (b : Upper.Kept (WrittenAt (t₀.session n x₀)) true 0 c φ (twist Z π) q (twist Z χ) Q A₀)
    (count : t₀.count = c.nodes) (width : t₀.width = n)
    (fees : ∀ i : Fin n, t₀.prices i.val = twist Z π i)
    (good : Correct t₀.1)
    (m : Marks (t₀.session n x₀) grades 0 c.nodes c.zone (twist Z χ))
    (reg : t₀.Regular (twist Z χ) grades)
    (match₀ : t₀.Match n x₀ y₀) :
    ∃ r', Shelf.Ok (renewed i₀ b₀ t₀ (t₀.unpack y₀)) c r' φ (twist Z π) q s Q A₀ A ∧
      (∀ i, r (r' i) = r i) ∧ (∀ i ∉ c.hidden, r' i = r i) ∧
      Flip.Encodes (prune i₀ b₀ true) (Spin.physical H) s ∧
      Contacts.Remap.Runs.Blocks t₀.count (fun o => ((t₀.unpack y₀).2.1.2 o).1) t₀.cuts ∧
      Pages.Compressed.Tracks (t₀.unpack y₀) t₀.cuts (t₀.addresses y₀) := by
  obtain ⟨r',lab,names,fixed,h,j⟩ := inp.after sp.labels ch view.clean.build.separate
  have z₀ := sp.lasting.across sp.leaves ch (W:=[]) (by simp)
  rw [List.append_nil] at z₀
  rw [← color] at u view res b m reg z₀
  rw [eq] at form
  obtain ⟨clear,hm⟩ := separate sp.labels inp view res form
  have a : Shelf.Ok (renewed i₀ b₀ t₀ (t₀.refreshed n x₀)) c r' φ (twist Z π) q s Q A₀ A :=
    ⟨clear.size,Script.upper_again b,count,u,view.legal,view.cross,clear,fees,names,inp.hid,
      fixed,lab,z₀.2,z₀.1,fun i q => (j i (fun e => q (c.hidden_subset e))).trans (scope i q)⟩
  have f := Script.partition good width match₀ (a.chain pair b rfl width fees good m reg)
  rw [Script.unpack_eq good f]
  exact ⟨r',a,h,j,hm,Script.divided good f,Script.tracked good f⟩

end NR15.Root.Mid
