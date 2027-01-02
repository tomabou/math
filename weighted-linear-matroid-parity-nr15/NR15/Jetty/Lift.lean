import NR15.Jetty.Chart
import NR15.Tier.HaInflate
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Jetty

open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Old
open Matrix Finset Skew Wedge Phys Front Classical
open Wedge.Spin Phys.Reader Branched Phys.Reader.Collect.ByOwner
open NR15.Root.High NR15.Root.High.Logbook NR15.Cedar NR15.Vote NR15.Radius
open Postorder Postorder.Split Contacts.Remap
variable {F : Type} [Field F] [DecidableEq F] {n m k l o j t a r : ℕ}
  {f g : Replace.Packet F} {i x : Fin n} {e : Fin m ↪ Fin n}
  {R : ℕ → ℕ → Prop} {color : Fin n → Bool} {μ : Fin n → Prop}
  {G : Matrix (Fin n) (Fin n) F}
local notation "P" => Old.area n f
local notation "Q" => Old.area m g
set_option maxHeartbeats 700000
open Branched.Refill
variable {X : Type} [Fintype X] {τ : Reprice.Task X n}
  {H H' : Form F (Fin n → F)} {y z : File F} {vs vs' : Fast.Ranges}
  {bit : ℕ → Bool}
local notation "u₀" => Old.replay τ y H
local notation "u₁" => Old.replay τ z H'
local notation "C" => Logbook.count

variable {b c d d' : ℕ} {old fresh : Fin n → ℤ}
  {U V : Set (Fin n)} {toll : Fin n → ℕ}
  {f' g' : Replace.Packet F} {y' : Fin m}
open NR15.Tangent NR15.Wade


theorem pullback (u : Chart e f f' b)
    (q : Gap f color μ r (b+k) (b+j) (b+o) (e y'))
    (v : o < f'.1) :
    Gap f' (color ∘ e) (μ ∘ e) r k j o y' := by
  have a : k < j := Nat.lt_of_add_lt_add_left q.order
  have c : j < o := Nat.lt_of_add_lt_add_left q.next
  have w := c.trans v
  have z := a.trans w
  refine ⟨a,c,v,(u.mem z).mp q.first,(u.mem w).mp q.mid,(u.mem v).mp q.last,
    fun i h => q.clean _ ((u.mem v).mpr h),?_,?_⟩
  · rw [← u.rank _ z.le,← u.rank _ w.le]
    exact q.long
  obtain ⟨x,t,d,t'⟩ := q.dark
  rw [u.area _ v] at t
  obtain ⟨x,h,rfl⟩ := t
  exact ⟨x,h,d,mt (u.mem w).mpr t'⟩

theorem meet (u : Course e f f' k j) (v : Course e g f' l j) : Coupled n f g k l := by
  have pin : (f.2.1.2 k).1 = (g.2.1.2 l).1 := by
    obtain ⟨i,s,t⟩ := u.pin
    exact s.trans ((v.pin.fixed).mpr t).symm
  have m : ∀ i ∈ P k, ∃ y ∈ Old.area m f' j, e y = i := by
    rw [u.zone]
    exact fun _ h => h
  refine ⟨u.left,v.left,u.zone.trans v.zone.symm,?_,?_⟩
  · intro i h
    obtain ⟨i,d,rfl⟩ := m _ h
    exact (u.count i d).trans (v.count i d).symm
  intro i h
  obtain ⟨i,d,rfl⟩ := m _ h
  exact Prod.ext pin ((u.here d).2.trans (v.here d).2.symm)

open NR53.Repair.Actual.Forest

variable [NeZero n] [NeZero m]

theorem elevate (u : Chart e f f' b) (v : Chart e g g' c)
    {D : Matrix (Fin m) (Fin m) F} {low high : Fin m → ℤ}
    (s : ∀ i, old (e i) = low i) (t₀ : ∀ i, fresh (e i) = high i)
    (w : ∀ i, G (e i) = inflate e D (e i))
    (h : Land f' g' D low high k) (q : y' ∈ Old.area m f' k) :
    Land f g G old fresh (b+k) := by
  obtain ⟨⟨l,d⟩,h⟩ := h
  have a := u.course d.left
  refine ⟨⟨c+l,meet (a.after d ⟨_,q⟩) (v.course d.right)⟩,?_⟩
  rw [a.zone]
  rintro _ ⟨i,p,rfl⟩
  obtain ⟨p₀,j₀⟩ := h i p
  refine ⟨by rw [s,t₀,p₀],?_⟩
  intro j
  rw [w]
  by_cases z : j ∈ Set.range e
  · obtain ⟨j,rfl⟩ := z
    rw [inflate_at, j₀]
    simp [Matrix.one_apply,e.injective.eq_iff]
  exact (inflate_block e D).outer (.inr z)

open NR53.Repair.Actual.Forest

theorem activePass (u : Chart e f f' b) (v : Chart e g g' c)
    {D : Matrix (Fin m) (Fin m) F} {low high : Fin m → ℤ}
    (s : ∀ i, old (e i) = low i) (t₀ : ∀ i, fresh (e i) = high i)
    (w : ∀ i, G (e i) = inflate e D (e i)) (pay : ∀ i, r ≤ toll (e i))
    (h : ∀ k j o i, Gap f' (color ∘ e) (μ ∘ e) r k j o i → Land f' g' D low high k) :
    Pass f g color μ toll G old fresh (Set.range e) b c f'.1 g'.1 := by
  refine ⟨u.within,v.within,?_⟩
  intro k j o i h₀ g₀ q
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h₀
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le ((Nat.le_add_right b k).trans q.order.le)
  obtain ⟨o,rfl⟩ := Nat.exists_eq_add_of_le ((Nat.le_add_right b j).trans q.next.le)
  have a := Nat.lt_of_add_lt_add_left g₀
  obtain ⟨i,rfl⟩ := u.within o a q.last
  have x := pullback u (q.enough (pay i)) a
  exact elevate u v s t₀ w (h k j o i x) x.first

end NR15.Jetty
