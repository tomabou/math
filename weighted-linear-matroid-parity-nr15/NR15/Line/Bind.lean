import NR15.Line.Compare

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.WP
open NR53 NR15.Run NR15.DP Finset
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {X Y Z : Type}
  {R V S P Q D E H U : Finset ℕ} {A : Columns F}
  {a b c d v w : Col F} {i j k l m n : ℕ} {x y t : F}
  {h u : ℕ} {s r : ℕ → ℕ} {γ χ : ℕ → Bool} {β η : Bool}


open Run.Flow Atlas
variable {B : ℕ} {chan : Channel F Z} {conf : Source.Params} {z z' : Z}
  {p q o : Atlas R V A} {root : ℕ} {r₀ r₁ : Reply F} {L W : List (Action F)}
  {act₀ : Action F} {x₁ x₂ : Head F} {pair : Duo F}
variable {T : Caps} {C : Cut V R A}
variable {mn mx k' i' j' : ℕ} {rows : Rows} {d₀ : Heap} {ref₀ ref₁ : Ref F}
  {v₀ : Vector F} {μ : Span} {sens : Sensor F X} {base : X}

open Back
namespace Line
variable {M : Model R V A} {D₀ D₁ D₂ : Level M} {o₁ o₂ : Atlas R V A}
  {s₀ s₁ : Front.State F X} {f₀ f₁ f₂ : Film F}

variable {a₀ a₁ a₂ : Log F}
variable {box : Station D₀ Z Y} {u₀ u₁ u₂ : Y}
variable {J : Zone D₀ X} {g : Front.Book R V A sens} {idx idx₁ idx₂ : Index F}
variable {w₀ w₁ w₂ w₃ w₄ : Point M Y} {deck : Deck F} {l₀ l₁ l₂ : List (Job F)}
  {tariff : Rate (Back.State F X)}

structure Bound (J : Zone D₀ X) (g : Front.Book R V A sens)
    (box : Station D₀ Z Y) (root : ℕ) (L : List (Action F))
    (i : ℕ) (d : Film F) (w t : Point M Y) : Prop where
  prior : active w.row i = false
  member : i < M.tickets
  ready : At J g box root L t
  save : t.row = record w.row i d
  base : t.base = w.base
  link : t.map.key (g.tag i) = t.map.key (key d)
  step : w.map.Next t.map
  fresh : ∀ j, w.map.Fresh j → t.map.Fresh j
  cheaper : ∀ o T, box.budget t.map o T t.base ≤ box.budget w.map o T w.base

namespace Bound
variable (e : Bound J g box root L i f₀ w₀ w₁)
include e

theorem history : History J w₀.map w₁.map (box.log w₀.base) (box.log w₁.base) := by
  rw [e.base];exact .only ⟨e.step,fun j _ => e.fresh j⟩

theorem high (v : Motion J box w₂ w₀ i) (l : i < k) :
    Motion J box w₂ w₁ k := v.pass l e.save e.history e.prior e.fresh

theorem paid : purse J g box o T w₁ + reserveFee J T i ≤ purse J g box o T w₀ := by
  have m := savings_one (J:=J) (T:=T) (f₀:=f₀) e.prior e.member
  have b : quota J.cfg g w₁.row = quota J.cfg g w₀.row := by rw [e.save];rfl
  have c := e.cheaper o T
  rw [purse,purse,b,show savings J T w₁.row = _ from congrArg (savings J T) e.save,
    show box.log w₁.base = box.log w₀.base from congrArg box.log e.base]
  omega
theorem activated : active w₁.row i = true ∧ anchor w₁.row i = f₀ := by
  rw [e.save];simp [active,anchor,record,store_same]
end Bound

theorem Lab.bind (h₀ : Lab J g chan box tariff) (e : At J g box root L w₀)
    (x : idOf f₀ = i) (u : key f₀ = g.tag i) (d : Saved J w₀.map (box.log w₀.base) f₁ b)
    (i₀ : i ∈ g.domain) (d₀ : idOf f₁ ∈ g.domain) (v : active w₀.row i = false)
    (agree₀ : w₀.map.Agrees (g.tag i) a) (y : w₀.map.Agrees (key f₁) a) (l : Present R a)
    (deck : Deck F) (lst : List (Job F)) :
    ∃ t, March sens J tariff chan box deck w₀ (bindAt f₀ f₁ :: lst) t lst 1 ∧
      Bound J g box root L i f₁ w₀ t := by
  obtain ⟨q,r,t,k,z⟩ := (h₀.port.passive e.ok).combine e.desk M.dag
    (h₀.mat.number i₀) d.number l agree₀ y
  have m := connected z agree₀ y l D₀.start
  have r₀ := e.dir.advance (History.only (m.1.up J.gap))
  have s : Stocked J g (box.log w₀.base) q i f₁ :=
    ⟨i₀,d₀,z.2.1,b,d.later z.1⟩
  let pt : Point M Y := ⟨q,record w₀.row i f₁,w₀.base,r⟩
  refine ⟨pt,?_,v,h₀.mat.bound i₀,⟨h₀.port.later e.ok m.2,r₀.record s,k⟩,rfl,rfl,z.2.1,z.1,
    fun _ => retained z (active_key agree₀ l) (active_key y l),h₀.port.cheaper e.ok m.2⟩
  rw [←u] at t
  refine Runs.emit (i:=0) (j:=0) ?_ rfl t
  change bindAs _ f₀ f₁ _ = _
  rw [bindAs,x];rfl

end Line
end NR15.WP
