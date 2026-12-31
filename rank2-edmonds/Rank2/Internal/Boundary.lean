import Rank2.Internal.Web

/-! Every proper side of a cut avoiding the initial vertex has a
single exit for the minimum-neighbour parent map. This remains true
when the side is disconnected. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Cut

variable {V A : Type} [Monoid A] {G : Web V A}

structure Priority (G : Web V A) where
  root : V
  rank : V → ℕ
  inj : Function.Injective rank
  parent : V → V
  step : ∀ v, v ≠ root → rank (parent v) < rank v ∧ G.edge v (parent v)
  least : ∀ v u, v ≠ root → G.edge v u → rank (parent v) ≤ rank u

namespace Priority
variable {p : Priority G} {S T : Set V} {i z v u : V}

def First (p : Priority G) (i : V) (S : Set V) :=
  i ∈ S ∧ ∀ x ∈ S, p.rank i ≤ p.rank x

structure Base (p : Priority G) (i z : V) (S : Set V) : Prop where
  avoids : p.root ∉ S
  first : p.First i S
  exit : p.parent i = z

theorem first_unique (h : p.First i S) (h' : p.First v S) : i = v :=
  p.inj (le_antisymm (h.2 _ h'.1) (h'.2 _ h.1))

theorem exists_first (p : Priority G) (hs : S.Nonempty) : ∃ i, p.First i S := by
  classical
  have he : ∃ n, ∃ i ∈ S, p.rank i = n := by obtain ⟨x,hx⟩ := hs; exact ⟨_,x,hx,rfl⟩
  obtain ⟨i,hi,hr⟩ := Nat.find_spec he
  exact ⟨i,hi,fun x hx => hr ▸ Nat.find_min' he ⟨x,hx,rfl⟩⟩

theorem exists_base (p : Priority G) (hr : p.root ∉ S) (hs : S.Nonempty) :
    ∃ i z, p.Base i z S := by
  obtain ⟨i,hi⟩ := p.exists_first hs
  exact ⟨i,_,hr,hi,rfl⟩

namespace Base

theorem mem (h : p.Base i z S) : i ∈ S := h.first.1

theorem ne (h : p.Base i z S) (hv : v ∈ S) : v ≠ p.root := by
  rintro rfl; exact h.avoids hv

theorem before (h : p.Base i z S) : p.rank z < p.rank i := by
  rw [← h.exit]
  exact (p.step i (h.ne h.mem)).1

theorem outside (h : p.Base i z S) : z ∉ S :=
  fun hz => h.before.not_ge (h.first.2 _ hz)

theorem edge (h : p.Base i z S) : G.edge i z := by
  rw [← h.exit]
  exact (p.step i (h.ne h.mem)).2

theorem earlier (h : p.Base i z S) (hv : v ∈ S) : p.rank z < p.rank v :=
  lt_of_lt_of_le h.before (h.first.2 _ hv)

theorem common (h : p.Base i z S) (hs : G.Split S) (hv : v ∈ S) (he : G.edge v z) :
    p.parent v = z := by
  have h₁ := p.least v z (h.ne hv) he
  have h₂ : p.parent v ∉ S := fun hh => (h.earlier hh).not_ge h₁
  have h₃ : G.edge i (p.parent v) :=
    (((hs i h.mem z h.outside h.edge v hv _ h₂).edges h.edge).mp (p.step v (h.ne hv)).2).2
  have h₄ := p.least i _ (h.ne h.mem) h₃
  rw [h.exit] at h₄
  exact p.inj (le_antisymm h₁ h₄)

theorem border (h : p.Base i z S) (hs : G.Split S) (hv : v ∈ S)
    (hu : u ∉ S) (he : G.edge v u) :
    G.edge v z ∧ G.edge i u :=
  ((hs i h.mem z h.outside h.edge v hv u hu).edges h.edge).mp he

theorem leave (h : p.Base i z S) (hs : G.Split S) (hv : v ∈ S) (he : ¬ G.edge v z) :
    p.parent v ∈ S := by
  by_contra hn
  exact he (h.border hs hv hn (p.step v (h.ne hv)).2).1

theorem induction (h : p.Base i z S) (hs : G.Split S) {P : V → Prop}
    (ha : ∀ v ∈ S, G.edge v z → P v)
    (hi : ∀ v ∈ S, ¬G.edge v z → P (p.parent v) → P v) :
    ∀ v ∈ S, P v := by
  suffices ∀ n : ℕ, ∀ v ∈ S, p.rank v = n → P v from fun _ hv => this _ _ hv rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro v hv hnv
    by_cases he : G.edge v z
    · exact ha _ hv he
    · exact hi _ hv he (ih _ (hnv ▸ (p.step v (h.ne hv)).1) _ (h.leave hs hv he) rfl)

end Base
end Priority

end Rank2.Internal.Cut

