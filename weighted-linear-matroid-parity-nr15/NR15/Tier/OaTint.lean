import NR15.Tier.EmServe
import NR53.PagePath
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Recovery.Book.Double
open Finset Substitute Substitute.Pool NR53.Recovery.Labels Mid Force
variable {F W : Type} [Field F] [DecidableEq F] {J K : Type*} {s : ℝ}
  {a : Argument F} {z : Region} {u : ℕ}

open Skew Skew.Hubs Wedge Wedge.Recover Groups Pins
variable {U H : Type} {D : Skew.Family F (Fin (size a)) U} {R : Hubs D H}
  {S : Set H} {π σ : Fin (size a) → ℤ}
  {Q : H → Tagged F (Fin (size a)) (Fin (count a))}
  {T : Finset U} {ref : ℕ → Option z.H}


def AtTip {n p : ℕ} (Q : Tagged F (Fin n) (Fin p)) (j : Fin n) (L : Set (Fin n))
    (π σ : Fin n → ℤ) (r : Pointer) (Y : Option Region) (m : ℕ) (B : Book F) (b : ℤ) :=
  ∀ (v : Mem F) c, Query π σ j L c b (atN n v) →
    let a : Argument F := (((m,p),r,B),v)
    match Y with
    | none => branch a = false ∧ responseTo Q j v (tip a)
    | some z => Serves a z (responseTo Q j v)

def Mandatory (a : Argument F) {D : Skew.Family F (Fin (size a)) U}
    (R : Hubs D H) (S : Set H) (π σ : Fin (size a) → ℤ)
    (Q : H → Tagged F (Fin (size a)) (Fin (count a))) (z : Region) (ref : ℕ → Option z.H) (T : Finset U) :=
  ∀ u ∈ T,
    Realizes π σ (forget (Q (R.tag u))) (stars F (R.hub (R.tag u)) (group R (R.tag u))) ∧
    AtTip (Q (R.tag u)) (R.hub (R.tag u)) (group R (R.tag u)) π σ
      (link a (R.hub (R.tag u)).val) ((ref (R.tip u).val).map z.atNode) (initial a) a.1.2.2 (σ (R.tip u))

theorem selected {r : Visit F} {L : Set (Visit F)}
    {D : Skew.Family F (Fin (size (arrive r.arg))) U} {R : Hubs D H}
    {π σ : Fin (size (arrive r.arg)) → ℤ}
    {Q : H → Tagged F (Fin (size (arrive r.arg))) (Fin (count (arrive r.arg)))}
    (s : registry F ⊆ L) (v : r ∈ L)
    (h : Mandatory (arrive r.arg) R S π σ Q r.region r.links T) :
    Coupled (directory L) ⟨r,v⟩ (targets R T π σ Q) (tips R T) := by
  intro k b q
  obtain ⟨u,h⟩ := h k.val k.property
  have e := h b _ q
  dsimp only [directory,tips]
  dsimp only at e
  cases m : r.links (R.tip k.val).val with
  | none =>
    rw [m] at e
    exact ⟨e.1,Pins.from_shot q e.2 u (fun _ => rfl)⟩
  | some j =>
    rw [m] at e
    obtain ⟨i,c,g,l⟩ := Serves.found e s
    exact ⟨i,c,g,fun y d => Pins.from_shot q (l y d) u (fun _ => rfl)⟩

end NR53.Recovery.Book.Double


namespace NR53.Recovery.Book.Double
open Finset Substitute Substitute.Pool NR53.Recovery.Labels Mid Force
variable {F W : Type} [Field F] [DecidableEq F] {J K : Type*} {s : ℝ}
  {a : Argument F} {z : Region} {u : ℕ}

open Skew Skew.Hubs Wedge Wedge.Recover Groups Pins
variable {U H : Type} [Fintype U] {D : Skew.Family F (Fin (size (arrive a))) U}
  {R : Hubs D H} {S : Set H} {π σ : Fin (size (arrive a)) → ℤ}
  {Q : H → Tagged F (Fin (size (arrive a))) (Fin (count (arrive a)))}
  {ref : ℕ → Option z.H} {ρ v : Fin (size (arrive a)) → F} {pin : Fin (size (arrive a))}
  {w g : ℤ} {A : Form F (Fin (size (arrive a)) → F)}
  {block : H → Set (Fin (count (arrive a)))} {cost : Fin (count (arrive a)) → ℤ}

set_option maxHeartbeats 650000 in
theorem install_selected
    (h : Budgeted (arrive a) z ref)
    (p : Packing.Shared (R.inputRow ρ) S (page (arrive a)))
    (t : Typed (sheet (arrive a)) R S π σ)
    (e : ∃ T, Wedge.confined R S T ∧
      (R.inputRow ρ).success (atN (size (arrive a)) (arrive a).2) T)
    (q : Query π σ pin {j | R.ofAxis j ∈ S} w g (atN (size (arrive a)) (arrive a).2))
    (prices : ∀ i, i ∈ S → Recover.Priced (Q i) (block i) cost)
    (dis : S.PairwiseDisjoint block)
    (small : ∀ i, i ∈ S → UnitAtEmpty (Q i))
    (blank : ∀ j, j ∈ S → Q j ∅ 0 0 1 1)
    (next : ∀ T, Wedge.confined R S T → (R.inputRow ρ).success (atN (size (arrive a)) (arrive a).2) T →
      Mandatory (arrive a) R S π σ Q z ref T) (label : pivot (arrive a) = pin.val) :
    Serves a z (Groups.setClaim R S ρ pin v A Q (atN (size (arrive a)) (arrive a).2)) := by
  classical
  let c := Groups.setClaim R S ρ pin v A Q (atN (size (arrive a)) (arrive a).2)
  let r : Visit F := ⟨a,z,ref,c⟩
  obtain ⟨_,_,_,l,d⟩ := p.transfer
  obtain ⟨T,u,g₀,_,_,b,y,j⟩ := set_job (A:=A) (v:=v) l d t e q prices dis small blank
  refine ⟨ref,c,built (r:=r) h ?_,fun _ => id⟩
  intro L m f
  rw [← label] at j
  have a₁ : (shortPage (arrive a)).n true - 1 = T.card := by omega
  rw [← a₁] at y
  exact ⟨⟨↥T,_,_,j,y,selected m f (next T u g₀)⟩⟩

end NR53.Recovery.Book.Double


namespace NR53.Packing
open Matrix Finset
variable {F : Type} [Field F] [DecidableEq F]
open Skew Skew.Hubs Skew.Fan Force Front
variable {x : Board} {U H : Type} {D : Skew.Family F (Fin x.n) U} {R : Hubs D H}
  {S : Set H} {i j : Fin x.n}
open Recovery Recovery.Book
variable {b : Bool}
open Recovery.Groups Recovery.Pins
variable {g : Grid F} {v : Mem ℤ} {l : Mem Pointer} {t : ℕ} {u : Bool}

open Substitute Substitute.Pool Wedge Wedge.Recover Recovery.Labels
variable {n p key id₀ : ℕ} {C : Mem Card} {a : Argument F} {w : Mem F}
  {π σ : Fin n → ℤ} {γ : Fin n → Bool} {pin : Fin n}
  {D : Skew.Family F (Fin n) U} {R : Hubs D H}
  {Q : H → Tagged F (Fin n) (Fin p)}
  {Z : Region} {d : H → Option Z.H} {b₀ : H → Set (Fin p)} {cost : Fin p → ℤ}
  {ρ z : Fin n → F} {c e : ℤ} {A : Form F (Fin n → F)}
open scoped Classical

variable [Fintype U]

set_option maxHeartbeats 850000 in
theorem Scan.serve_selected (h : Scan R S pin π σ Q ρ Z d key C g w)
    (data : page (route a) = storeSeed (seed n key pin.val C g w l))
    (mass : initial a = Z.m) (lim : p ≤ Z.N) (names : count a = p) (active : branch a = true)
    (q : Query π σ pin {i | R.ofAxis i ∈ S} c e (atN n (route a).2))
    (yes : ∃ T, Wedge.confined R S T ∧ (R.inputRow ρ).success (atN n (route a).2) T)
    (next : ∀ T, Wedge.confined R S T → (R.inputRow ρ).success (atN n (route a).2) T →
      ∀ u ∈ T, Double.AtTip (Q (R.tag u)) (R.hub (R.tag u)) {i | R.ofAxis i = R.tag u} π σ
        (l (R.hub (R.tag u)).val) ((d (R.tag u)).map Z.atNode) Z.m (arrive a).1.2.2 (σ (R.tip u))) :
    Double.Serves a Z (responseTo (onSet R S ρ pin z A Q) pin (route a).2) := by
  have out := parse data
  have nn : Book.size (arrive a) = n := congrArg (fun p => p.1.1) out
  subst n p
  obtain ⟨t,u,r,s,b⟩ := h.read
  obtain ⟨block,cost,prices,dis⟩ := h.prices
  have eq : Book.link (arrive a) = l := congrArg (fun p => p.2.2.2.2.2) out
  have bud := budgeted t b (a:=arrive a) out (h.links.tabulate (Board.cards _) t) mass lim active
  refine Double.install_selected (R:=R) (S:=S) (ρ:=ρ) (pin:=pin) (π:=π) (σ:=σ)
    (A:=A) (Q:=Q) (v:=z) bud ?_ ?_ yes q prices dis h.small h.zero ?_ ?_
  · have R' : Ready (baseOf _ key C) (R.inputRow ρ) S :=
      ⟨t.index,t.owner,t.live,t.small,t.tip⟩
    rw [show page (arrive a) = _ from out]
    exact R'.shared u
  · have eq₁ := congrArg (fun y : Page F => y.2.2.2.1) out
    change sheet (arrive a) = _ at eq₁
    rw [eq₁]
    exact (baseOf _ key C).cards.typed t r s
  · intro T yy h₀ j jy
    have y := yy _ jy
    refine ⟨h.star _ y,?_⟩
    erw [refOf_tip (Z:=Z) (d:=d) y,eq]
    have ma : initial (arrive a) = Z.m := mass
    rw [ma]
    exact next _ yy h₀ _ jy
  exact congrArg (fun y : Page F => y.1.2.1) out

end NR53.Packing


