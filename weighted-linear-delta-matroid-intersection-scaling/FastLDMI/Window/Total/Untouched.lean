import FastLDMI.Window.Total.Single

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Star Scan Polar Bundle Arbor Motion
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K]
  [Fintype U] [DecidableEq U] {h i j k : V} {B : Matrix V V K}
  {L M : Polar.Change V K} {P : Tier.Book V K} {Y : Tier.Bin V K} {θ : ℤ} {x y : Store V K} {d : Decision V K}
  {u : ℤ} {f g : V → K} {t : Finset V} {z : Trace (H V)}
variable {s : State (H V) K} {c : ℤ} {r : H V → ℕ} {m n : ℕ}
  {v : H V → Option (H V)} 

namespace Total
open Port
variable {m₀ : V → V} {d₀ U₀ J : Finset V}

theorem forbidden (alt : Alt B) (n : i ∉ t) (e : Stopped m₀ B (insert i t))
    (h : Pass (Motion.head m₀ t) (extend B) (source V K) ((extend B) (inl i))) : False := by
  obtain ⟨D,k,l⟩ := (Port.pass_iff ..).mp h
  obtain ⟨d,u,a,b,_,r⟩ := expose k
  rw [r] at l
  have v : Touches B (spread m₀ d ∪ u) u i := l
  obtain ⟨j,rfl⟩ := v.chosen
  have x := b (mem_singleton_self j)
  apply e i
  refine ⟨mem_insert_self ..,j,mem_insert_of_mem x,fun g => n (g.symm ▸ x),d,a,?_⟩
  rw [show spread m₀ d ∪ {i,j} = insert i (spread m₀ d ∪ {j}) by ext; simp]
  exact v.reg alt

theorem unhit (u : Base m₀ B t) (w : Stopped m₀ B t) (s₀ : s.Closed u.proper.model)
    (n : i ∉ t) (p : ∀ j, m₀ j = m₀ i → j = i)
    (e : Stopped m₀ B (insert i t)) : s.mode (inl i) = .off := by
  by_contra r
  have v := s₀.valid.label_touch (i := inl i) r
  obtain ⟨j,_,z⟩ := u.real w s₀.valid n
  have f : j = i := u.point w s₀ p ((u.group_iff w s₀).mpr
    (by rw [← z]; exact (s₀.valid.shape.fix _).symm))
  subst j
  rw [z] at v
  apply forbidden u.alt n e
  apply (s₀.detects_iff u.proper _).mp
  have k := s₀.valid.prev (i := inl i) r
  cases v₀ : s.parent (inl i) with
  | none =>
    rw [v₀] at v; exact (v rfl).elim
  | some a =>
    rw [v₀] at k v
    refine ⟨a,k,?_⟩
    change (extend B) (inl i) ⬝ᵥ s.vector a ≠ 0 at v
    rw [State.vector_dot] at v
    exact v

theorem idle (u : Base m₀ B t) (w : Stopped m₀ B t) (s₀ : s.Closed u.proper.model)
    (n : i ∉ t) (p : ∀ j, m₀ j = m₀ i → j = i)
    (e : Stopped m₀ B (insert i t)) :
    (plan m₀ B t s).mode i = .off := by
  rw [plan,Motion.lower]
  simp [n,unhit u w s₀ n p e]

end Total

end
end FastLDMI.Gliding
