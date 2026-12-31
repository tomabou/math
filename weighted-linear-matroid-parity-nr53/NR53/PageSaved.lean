import NR53.PageOrigin
import NR53.BookPromote
import NR53.BookHandles
import NR53.PageArchive
import NR53.PageChildLinks
import NR53.PageLimits

/-! Install a call at a physical internal page using its local array data and the already verified visits for descendant queries. No solver or cost is supplied by the caller. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Packing
open Matrix Finset
variable {F : Type} [Field F]
open Skew Skew.Hubs Skew.Fan Force Front

section
variable {x : Board} {U H : Type} {D : Skew.Family F (Fin x.n) U} {R : Hubs D H}
  {S : Set H} {i j : Fin x.n}
open Recovery Recovery.Book
variable {b : Bool}
open Recovery.Groups Recovery.Pins
variable {g : Grid F} {v : Mem ℤ} {l : Mem Pointer} {t : ℕ} {u : Bool}
open Substitute Substitute.Pool Wedge Wedge.Recover Recovery.Labels
variable [DecidableEq F] [Fintype U] {r : Argument F} {Z : Region} {f : ℕ → Option Z.H}
  {D₀ : Skew.Family F (Fin (Book.size (arrive r))) U} {R₀ : Hubs D₀ H}
  {G : R₀.Resolution} {k : H} {pin : Fin (Book.size (arrive r))}
  {π σ : Fin (Book.size (arrive r)) → ℤ}
  {A : Form F (Fin (Book.size (arrive r)) → F)}
  {Q : H → Tagged F (Fin (Book.size (arrive r))) (Fin (count (arrive r)))}
  {z : Fin (Book.size (arrive r)) → F} {c d : ℤ} {key : ℕ} {o : Mem Info}

set_option maxHeartbeats 550000 in
theorem install
    (h : Ready (layout (Book.size (arrive r)) key o) R₀ {j | G.together k j})
    (data : page (arrive r) = (layout (Book.size (arrive r)) key o).inner g v u pin.val l)
    (a : Contact (layout (Book.size (arrive r)) key o) (R₀.inputRow (G.row k)) {j | G.together k j} g u)
    (p : ∀ i, v i.val = π i) (s : ∀ i, σ i = sign (o i.val).2.2)
    (e : G.full k) (m : G.row k pin ≠ 0)
    (q : Query π σ pin {j | G.together k (R₀.ofAxis j)} c d (atN (Book.size (arrive r)) (arrive r).2))
    (zero : ∀ j, G.together k j → Q j ∅ 0 0 1 1)
    (links : Selected (atlas F) (arrive r) Z f R₀ {j | G.together k j} π σ Q (G.row k))
    (y : Bound (layout (Book.size (arrive r)) key o) Z)
    (b : Links ((layout (Book.size (arrive r)) key o).booklets v u) Z f)
    (mass : initial r = Z.m) (names : count r ≤ Z.N) (active : branch r = true) :
    Serves r Z (Groups.claim G k pin z A Q (atN (Book.size (arrive r)) (arrive r).2)) := by
  let C := Groups.claim G k pin z A Q (atN (Book.size (arrive r)) (arrive r).2)
  let entry : Visit F := ⟨r,Z,f,C⟩
  refine ⟨f,C,built (r:=entry) ?_ ?_,fun _ => id⟩
  · exact budgeted h y data b mass names active
  intro L e₁ y₁
  exact origin (w:=directory L) (n:=⟨entry,y₁⟩) (D₀:=D₀) (R₀:=R₀)
    (G:=G) (k:=k) (pin:=pin) (π:=π) (σ:=σ) (A:=A) (Q:=Q) (z:=z)
    (c:=c) (d:=d) (key:=key) (o:=o) (g:=g) (v:=v) (l:=l) (u:=u)
    h data a p s e m q zero (links.raise e₁) rfl

end

/-! Mathematical formation data and the storage needed by a single full part. -/
section
variable {n : ℕ} {U H : Type} {D : Skew.Family F (Fin n) U} {R : Hubs D H}
  {S : Set H} {i j : Fin n}
open Recovery Recovery.Book
variable {b : Bool}
open Recovery.Groups Recovery.Pins
variable {g : Grid F} {v : Mem ℤ} {l : Mem Pointer} {t : ℕ} {u : Bool}
open Wedge Wedge.Recover Substitute Substitute.Pool Recovery.Labels
variable {p key id₀ : ℕ} {C : Mem Card} {a : Argument F} {w : Mem F}
variable {π σ : Fin n → ℤ} {γ : Fin n → Bool} {pin : Fin n}
open scoped Classical
variable {Z : Region} {d : H → Option Z.H}
variable [Fintype U] {G : R.Resolution} {k : H} {Q : H → Tagged F (Fin n) (Fin p)} 
  {A : Form F (Fin n → F)} {z : Fin n → F} {c e : ℤ}

structure Layer (G : R.Resolution) (k : H) (pin : Fin n) (π σ : Fin n → ℤ)
    (Q : H → Tagged F (Fin n) (Fin p)) (Z : Region) (d : H → Option Z.H) 
    (key : ℕ) (C : Mem Card) (g : Grid F) (w : Mem F) : Prop where
  full : G.full k
  piv : G.row k pin ≠ 0
  clean : R.NoInside D.B
  zero : ∀ j, G.together k j → Q j ∅ 0 0 1 1
  star : ∀ j, G.together k j → Realizes π σ (forget (Q j)) 
    (stars F (R.hub j) {i | R.ofAxis i = j})
  links : FamilyLinks {j | G.together k j} Z d
  saved : ∃ (γ : Fin n → Bool) (f : Fin n → Z.I),
    Archive R {j | G.together k j} π γ C ∧
    Match R {j | G.together k j} γ Z f key ∧
    (∀ i, σ i = sign (γ i)) ∧ Graded D.B γ Bool.not ∧ 
    (∀ i, G.row k i ≠ 0 → γ i = γ pin) ∧
    (∀ i : Fin n, G.together k (R.ofAxis i) → w i.val = G.row k i) ∧
    ∀ i j : Fin n, G.together k (R.ofAxis i) → G.together k (R.ofAxis j) →
      R.ofAxis i ≠ R.ofAxis j → γ i = true → γ j = false → (if π i + π j = 0 then g i.val j.val else 0) = D.B i j

theorem Layer.read (h : Layer G k pin π σ Q Z d key C g w) :
    Ready (baseOf n key C) R {j | G.together k j} ∧ 
    Contact (baseOf n key C) (R.inputRow (G.row k)) {j | G.together k j}
      (contactsOf n C g w) (!(C pin.val).1.2.1) ∧ 
    (∀ i, gradeAt n C i.val = π i) ∧ (∀ i, σ i = sign (snapshot n C i.val).2.2) ∧ 
    Bound (baseOf n key C) Z ∧ ∀ i, σ i % 2 = 1 := by
  obtain ⟨γ,f,t,r,s,y,m,b,j⟩ := h.saved
  have a : Archive (R.inputRow (G.row k)) {j | G.together k j} π γ C :=
    ⟨t.owner,t.real,t.row,t.price,t.slim,t.tip⟩
  refine ⟨t.ready _,a.contact _ h.clean y m b j,t.recorded,?_,r.fits t,?_⟩
  · intro i
    rw [s,captured,t.row]
  intro i
  rw [s,sign]
  split <;> decide

/-! A successful request is certified from the archived entries for that request, with no need to construct dense pages in advance. -/
section
variable [DecidableEq F]

def Requests (G : R.Resolution) (k : H) (π σ : Fin n → ℤ)
    (Q : H → Tagged F (Fin n) (Fin p)) (Z : Region) (d : H → Option Z.H)
    (l : Mem Pointer) (v₀ : Mem F) (B : Recovery.Book F) :=
  ∀ T, Wedge.confined R {j | G.together k j} T →
    (R.inputRow (G.row k)).success (atN n v₀) T → ∀ u ∈ T, 
    AtSign (Q (R.tag u)) (R.hub (R.tag u)) {i | R.ofAxis i = R.tag u} π σ 
      (l (R.hub (R.tag u)).val) ((d (R.tag u)).map Z.atNode) Z.m B (σ (R.tip u))

set_option maxHeartbeats 720000 in
theorem Layer.serve (h : Layer G k pin π σ Q Z d key C g w)
    (data : page (route a) = storeSeed (seed n key pin.val C g w l)) 
    (mass : initial a = Z.m) (lim : p ≤ Z.N) (names : count a = p) (active : branch a = true)
    (q : Query π σ pin {i | G.together k (R.ofAxis i)} c e (atN n (route a).2))
    (next : Requests G k π σ Q Z d l (route a).2 (arrive a).1.2.2) :
    Serves a Z (responseTo (mount G k pin z A Q) pin (route a).2) := by
  have out := parse data
  have nn : Book.size (arrive a) = n := congrArg (fun p => p.1.1) out
  subst n p
  obtain ⟨t,u,r,s,b,y⟩ := h.read
  have eq : Book.link (arrive a) = l := congrArg (fun p => p.2.2.2.2.2) out
  apply install (D₀:=D) (R₀:=R) (G:=G) (k:=k) (pin:=pin) (π:=π) (σ:=σ) 
    (A:=A) (Q:=Q) (z:=z) (c:=c) (d:=e) (key:=key) (o:=snapshot _ C) 
    (f:=refOf (Z:=Z) R {j | G.together k j} d) (v:=gradeAt _ C)
    (g:=contactsOf _ C g w) (u:=!(C pin.val).1.2.1) (l:=l) 
    t out u r s h.full h.piv q h.zero _ b (h.links.tabulate (Board.cards _) t) mass lim active
  refine ⟨y,fun T f m i j => ?_⟩
  apply AtSign.handles (h.star _ (f i j))
  rw [refOf_tip (f i j),eq]
  have ma : initial (arrive a) = Z.m := mass
  rw [ma]
  exact next T f m i j

end

/-! Footprints of saved pages. Loading a requested page overwrites just its own address. -/
section
variable [DecidableEq F] {B : Recovery.Book F} {W : Set ℕ} {s : ℕ} {ρ : Fin n → ℤ}

def Saved (G : R.Resolution) (k : H) (π σ : Fin n → ℤ)
    (Q : H → Tagged F (Fin n) (Fin p)) (Z : Region) (d : H → Option Z.H)
    (l : Mem Pointer) (B : Recovery.Book F) (W : Set ℕ) :=
  ∀ j, G.together k j →
    Book.available (Q j) (R.hub j) {i | R.ofAxis i = j} π σ
      (l (R.hub j).val) ((d j).map Z.atNode) Z.m B W

theorem Saved.requests {B' : Recovery.Book F} {v₀ : Mem F}
    (h : Saved G k π σ Q Z d l B W) (eq : Set.EqOn B B' W) :
    Requests G k π σ Q Z d l v₀ B' :=
  fun _ h₁ _ u t => (h _ (h₁ u t) _ eq).at_sign _

omit [DecidableEq F] in
theorem before_load (q : a.1.2.1.2.1 ∉ W) :
    Set.EqOn a.1.2.2 (loadPage a).1.2.2 W := by
  intro i t
  have e : i ≠ a.1.2.1.2.1 := fun h => q (h ▸ t)
  unfold loadPage
  split
  · exact (ite_eq_right e).symm
  rfl

omit [DecidableEq F] in
theorem query_of_add {M : Set (Fin n)} (q : Query ρ σ pin M c e z)
    (a : ∃ t, ∀ i ∈ M, i ≠ pin → ρ i = π i + t) : ∃ y, Query π σ pin M y e z := by
  obtain ⟨t,s⟩ := a
  refine ⟨c-t,q.nonzero,fun i m => ?_⟩
  obtain ⟨l,p,b,r⟩ := q.supported i m
  exact ⟨l,p,eq_sub_iff_add_eq.mpr ((s i l p).symm.trans b),r⟩

end

end

end NR53.Packing
