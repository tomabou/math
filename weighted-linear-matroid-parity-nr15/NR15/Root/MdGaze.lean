import NR15.Root.MdStacks
import NR15.Root.MdTaken
import NR15.Root.MdSurvey
import NR15.Root.MdShelf
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Slice
open NR15.Hull NR15.Filtered NR53.Skew
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Matrix Finset Wedge Wedge.Spin Phys Front NR15.Reel NR15.Height
open Branched Branched.Refill NR15.Spur
open NR53.Postorder NR53.Postorder.Split NR53.Contacts.Remap
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n d N H Q b c k l a t q s u v r z x y : ℕ} [NeZero n]
  {i j : Fin n} {V : Fin n → F} {A B K W G : Matrix (Fin n) (Fin n) F}
  {κ : Replace.Packet F} {μ : Fin n → Prop}
  {α : Spin.Structure (Fin n)} {π P σ : Fin n → ℤ} {r₀ : Bool}
  {T : FamilyOut F (Fin n)} {E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {m : Mem Bool} {Z : List (Fin n)} {D : Postorder.Split.Table} {p₀ : Mem ℕ}
  {ι : Type*} {S : ι → ℝ} {δ : ℝ}
local notation "Γ" => orderTag n κ
local notation "zone" => Old.area n κ
local notation "tip" => Old.pin n κ
variable {χ : Fin n → Bool} {pick : ℕ → Prop} {L : Layers}
local notation "fin" => Runs.tip D
local notation "src" => block L
local notation "lo₀" => start L
local notation "hi₀" => stop L

local notation "φ" => compact n κ L p₀
local notation "Λ" => orderTag n (compact n κ L p₀)
local notation "place" => Old.area n (compact n κ L p₀)
local notation "ax" => Old.pin n (compact n κ L p₀)
local notation "u₁" => Old.delta n κ
local notation "u₂" => Old.delta n (compact n κ L p₀)
local notation "slot" => lengthAt (orderTag n (compact n κ L p₀))
local notation "begin₀" => beginAt (orderTag n (compact n κ L p₀))


local notation "loc" => address n L p₀

variable {p : Fin n}

open NR53.Nested
variable {b₀ : Mem Bool} {R : Grid F}

def tabRows (n : ℕ) (b₀ : Mem Bool) (f : Grid F) :=
  let a := Compact.build b₀ n
  let y := NR53.rectangle (Compact.count a) n (fun i => f (Compact.row a i))
  tab (fun _ => (0:F)) n (fun i => y (Compact.whereIs a i))

omit [NeZero n] in
theorem tabRows_eq (f : Grid F) (q : b₀ i.val = true) (j : Fin n) :
    tabRows n b₀ f i.val j.val = f i.val j.val := by
  have w := (Compact.built b₀ n).right i.val i.isLt q
  rw [tabRows,tab_in _ _ i.isLt,rectangle_in _ w.1 j.isLt,w.2]

theorem paid_rows {X : Type} {f : (X × ℕ) × ℕ → F}
    (w : Fixed F f) (a : ι → ℕ × Mem Bool × X) (h : Budget S)
    (t : ∀ i, Match.Room (a i).1 (Compact.Size (a i).2.1 (a i).1) (S i)) :
    Paid F a (fun i => tabRows (a i).1 (a i).2.1 (fun j k => f (((a i).2.2,j),k))) S := by
  let A := ℕ × Compact.Directory × X
  let v := fun i => ((a i).1,Compact.build (a i).2.1 (a i).1,(a i).2.2)
  have g := Paid.input (F:=F) (a:=a) (T:=S)
  have y : Paid F a v S := g.fst.pair
    (((g.snd.fst.pair g.fst).seq (Compact.pay_build _ h (fun i => (t i).1))).pair g.snd.snd)
  have d : Fixed F (fun x : A => Compact.count x.2.1) := by circuit
  have c : Fixed F (fun x : (A × ℕ) × ℕ =>
    ((x.1.1.2.2,Compact.row x.1.1.2.1 x.1.2),x.2)) := by circuit
  have b := d.payRect .left (c.seq w) v h (fun i => by
    have e : Compact.count (v i).2.1 = Compact.Size (a i).2.1 (a i).1 := (Compact.built _ _).size
    rw [e]
    exact ⟨(t i).2.1,(t i).1,(t i).2.2⟩)
  have r : Fixed F (fun x : ((A × Grid F) × ℕ) =>
    x.1.2 (Compact.whereIs x.1.1.2.1 x.2)) := by circuit
  have z : Fixed F (fun _ : A × Grid F => (fun _ : ℕ => (0:F))) := by circuit
  exact (y.pair (y.seq b)).seq
    (Fixed.left.fst.payTab z r _ h (fun i => (t i).1))

def choose (f : Frame F) (V : Grid F) (i j : ℕ) :=
  if f.2.2 i j then f.2.1 i j else V i j

def observe (n : ℕ) (κ : Replace.Packet F) (D : Postorder.Split.Table)
    (p₀ : Mem ℕ) (b m u : Mem Bool) (R V : Grid F) :=
  tabRows n b (choose (process n κ D p₀ b m R) (showAll n κ D p₀ u b V))

/-- All first contacts, including the top, indexed by the original axis labels. -/
structure ContactsAt (κ : Replace.Packet F) (χ : Fin n → Bool)
    (K : Matrix (Fin n) (Fin n) F) (V : Grid F) : Prop where
  hit : ∀ i j t, χ i = true → χ j = false → Meeting κ (fun _ => True) i j t →
    V i.val j.val = through κ (fun _ => True) K t i j
  miss : ∀ i j, χ i = true → χ j = false → ¬Shared κ (fun _ => True) i j →
    V i.val j.val = through κ (fun _ => True) K κ.1 i j

variable {above below : ℕ → Prop} {V₀ : Grid F} {m₀ : Mem Bool}

theorem observed (h : Raw n χ κ D p₀)
    (v : Stacks n κ below above (fun _ => True))
    (y : Picked κ.1 D below m) (z : Picked κ.1 D above m₀)
    (c : ∀ i : Fin n, b₀ i.val = χ i)
    (a : Alt K) (b : Match.Lined χ K R)
    (d : Match.Lined χ (through κ below K κ.1) V₀) :
    ContactsAt κ χ K (observe n κ D p₀ b₀ m m₀ R V₀) := by
  have g := survey h y c a b
  have B := z.partition
  have H := through_alt a κ below κ.1
  constructor
  · intro i j t r s w
    have q := (c i).trans r
    rw [observe,tabRows_eq _ q j,choose]
    rcases (v.covers _ w.bound).mp trivial with e | e
    · have f : Meeting κ below i j t := ⟨w.bound,e,w.left,w.right,fun x h _ => w.first x h trivial⟩
      obtain ⟨u,p⟩ := g.found i j t r f
      rw [u,if_pos rfl,p,v.entry h w.bound e a w.left w.right]
    have f : Meeting κ above i j t := ⟨w.bound,e,w.left,w.right,fun x h _ => w.first x h trivial⟩
    have u : ¬Shared κ below i j := by
      rintro ⟨l,p,z,x,y⟩
      rcases lt_or_ge l t with l' | l'
      · exact w.first l l' trivial x y
      exact v.separate _ w.bound e _ p z (h.nested l' p w.left x)
    rw [g.absent i j r u,if_neg Bool.false_ne_true,showAll,lookup_eq q,
      B.visible h d H c f r s,v.exit h w.bound e a w.left w.right]
  intro i j r s w
  have q := (c i).trans r
  have u (p : ℕ → Prop) : ¬Shared κ p i j := by
    rintro ⟨k,t,_,x,y⟩
    exact w ⟨k,t,trivial,x,y⟩
  rw [observe,tabRows_eq _ q j,choose,g.absent i j r (u _),if_neg Bool.false_ne_true,
    showAll,lookup_eq q,B.absent h d H c r s (u _),v.transport h le_rfl]

open NR53.Wedge.Spin.Deferred NR53.Wedge.Spin.Deferred.Nested NR15.Root.Mid
  NR53.Branched.UpperFile

theorem ContactsAt.seen {z : Shelf F} {γ : Upper (Fin n)} {r ρ : Fin n → Fin n}
    {τ : Fin n → ℤ} {M : Form F (Fin n → F)}
    (h : Raw n χ z.old D p₀)
    (q : ContactsAt z.old χ (Spin.physical (forestForm M E)) V₀)
    (v : Shelf.Ok z γ r ρ π τ χ T E M) :
    Shelf.Seen z V₀ γ r ρ π τ χ T E M := by
  obtain ⟨e,u⟩ := v.tape.routes v.length v.openAt
  let g := orderTag n z.old
  have y (k : ℕ) (l : k ≤ z.old.1) (I : Set (Fin n)) (A : Form F (Fin n → F))
      (b : k < z.old.1 → ∀ i, g.zone k i ↔ i ∈ I)
      (a : g.Readout (g.motion (forestForm M E)) k I A) :
      recall r z.old χ V₀ k I A := by
    intro i x f j t d _ p
    have y := a i x j t
    have m : ¬g.Seen k i j := by rintro ⟨h,e,w⟩; exact p h e w
    rw [if_neg m] at y
    refine Eq.trans ?_ y
    change V₀ i.val j.val = Spin.physical ((orderTag n z.old).motion (forestForm M E) k) i j
    rw [travel h.tape _ l]
    rcases l.eq_or_lt with rfl | s
    · exact q.miss i j f d (by rintro ⟨k,l,_,x,y⟩;exact p k l ⟨x,y⟩)
    exact q.hit i j _ f d ⟨s,trivial,(b s _).mpr x,(b s _).mpr t,
      fun k u _ a b => p k u ⟨a,b⟩⟩
  exact ⟨e.map (fun k l I A b => y k l.le I A (fun _ => b)),y _ le_rfl _ _ (fun b => (lt_irrefl _ b).elim) u⟩

end NR15.Root.Slice
