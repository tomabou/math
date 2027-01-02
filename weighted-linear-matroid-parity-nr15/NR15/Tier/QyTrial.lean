import NR15.Tier.QxLaunch
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Recovery.Mid.Fir.Fast
open Contacts Finset
open NR53.Branched Rescan.Period Rescan.Period.Partition Phys Wedge Wedge.Recover
open Wedge.Spin Wedge.Spin.Deferred Wedge.Spin.Deferred.Nested
open Matrix Skew
open scoped Classical
variable {n : ℕ} {F : Type} [Field F] [DecidableEq F]
  {α : Structure (Fin n)} {c : Upper (Fin n)}
  {π f σ : Fin n → ℤ} {root pin ρ : Fin n → Fin n}
  {s : Fin n → Bool} {r : Bool}
  {P : FamilyOut F (Fin n)}
  {A₀ : Wedge.Ext F (Fin n → F) ≃ₗ[F] Wedge.Ext F (Fin n → F)}
  {A : Form F (Fin n → F)} {i j : Fin n}

open Book.Double
variable {u : Supply F} {live : Mem Bool} {δ : ℝ} {solve : Book.Solver F} {k : ℕ}

open NR15.Tier.Track NR15.Height

open Phys.Reader.Collect.Balance
open NR53.Postorder.Split.Pages.Compressed
variable {M : Mem (Front.Pile F)} {D : ℕ} {J : Type*} {T : J → ℝ}
open Segments


set_option maxHeartbeats 2900000 in
theorem trialed [NeZero n] (w : Station n u live c root ρ π f s P A₀ A)
    (g : Uses n u.1.2 M) (b₀ : Bounded M n D)
    (small : Bands.Compact n u.2.1 u.1.2)
    (e : 0 < δ) (ok : Roof.Solves δ solve k) :
    let x := ((skin u,M),live)
    let y := trial solve x
    Verified (orderTag n u.1.2) π c.zone s P A₀ f A y ∧
      (ends u).1 ≤ 4*(shade n u).card + 2 ∧
      Accepted δ solve k x
        (trialTime δ n u.1.2.1 (shade n u).card D (ends u).1 (Fir.labels n y).card) := by
  have de := w.width
  subst n
  have se := w.bits
  subst s
  obtain ⟨pin,val,inside,outside⟩ := w.name
  have b := w.upper.kept.taped.built
  obtain ⟨base,ep,sl,lb⟩ := outside.partition b w.labels w.fits inside
  subst pin
  have sp : (orderTag u.1.1 u.1.2).Span 0 u.1.2.1 c.zone := by
    simpa only [Nat.zero_add,w.length] using w.upper.kept.taped.span
  have h : Plan u.1.1 u := plan rfl (fun i => lt_of_eq_of_lt (val i) (base.pin i).isLt) sp
  have l : Layout u 0 base := ⟨val,sl⟩
  have a := w.upper.map (u₁:=recall base.pin u.1.2 (color u) u.2.2.2.2)
    (fun _ _ _ _ _ p i l m j g y z => p i l m j g y
      (fun e => z (joined_pin w.labels inside w.scope e)))

  have shape := columns w.upper w.length
  have positive := certified w.upper w.length small
  have width := Segments.size positive rfl
  let kit₀ := kit h positive g shape
  have tree : Active kit₀ 0 u.1.2.1 c.full f (voice u) P A₀ := by
    have v := Active.upper kit₀ l a lb w.fits l Away.refl
      (fun i _ => ⟨congrFun w.prices i,rfl⟩) (fun i => by unfold signs;split <;> decide)
      (by rw [Nat.zero_add,w.length])
    rw [Nat.zero_add,← w.length] at v
    exact v
  obtain ⟨S,sub,water,rated⟩ := tree.kept
  have flow := water.stream
  have m := Away.of_span (u:=u) (Nat.zero_le _) sp disjoint_compl_right
  obtain ⟨part,Θ,d,cx⟩ := water.packed.context
  have px := flow.prices_top m (fun i v => (congrFun w.prices i).trans (w.external i v).symm)
  have display : Displays u live c.zone := w.mask
  have z := (perfect h positive g shape).1
  have j := cx.top_join (r:=make (skin u,M)) display px w.legal rfl z.initial z.past
  have vw := flow.view m display cx.toContext px w.blank w.legal w.top
    (fun i v => (val _).trans (congrArg Fin.val (inside i v))) w.scope
    (fun _ v => w.labels.inside b v)
  obtain ⟨cost,result⟩ := j.assess vw e ok
  have v := cx.toContext.accept m px display
    (fun i a z d => outside.tips i a z (Fin.ext ((val i).symm.trans d))) result
  rw [w.prices] at rated
  have z₀ : Verified (orderTag u.1.1 u.1.2) π c.zone (color u) P A₀ f A
      ((mounted u M live).answer solve) := verified v sub rated b.good w.legal
  have request := ready_eq h positive g shape live
  have now : trial solve ((skin u,M),live) = (mounted u M live).answer solve :=
    congrArg (fun x : Packing.Launch F => x.answer solve) request
  refine ⟨now.symm ▸ z₀,width,⟨D,b₀,le_max_left _ _⟩,?_,kit₀.graph.forest none,?_,?_,?_,?_⟩
  · rw [ends_skin]
    exact width
  · rw [request]
    exact cost
  · change (shade u.1.1 u).card ≤ kit₀.graph.volume
    rw [kit₀.graph.size]
    exact (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  · rw [kit₀.graph.width]
    change u.1.1 ≤ _
    omega
  rw [request]
  change tariff _ kit₀.graph.volume _ _ ≤ _
  rw [kit₀.graph.size,kit₀.graph.width]
  apply le_trans _ (le_max_right _ _)
  exact le_of_eq (congrArg
    (fun y => tariff (9/4+δ) ((shade u.1.1 u).card + 2*(ends u).1+1)
      (u.1.1+u.1.1+(2*(ends u).1+2*(ends u).1)+1) (Fir.labels u.1.1 y).card) now.symm)

end NR53.Recovery.Mid.Fir.Fast
