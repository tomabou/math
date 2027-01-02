import NR15.Back.Past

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

namespace Back
open Front (Book Fit Chief Query Step Sync)
variable {g : Book R V A sens} {s₀ s₁ s₂ : Front.State F X}
  {r₂ : Reply F} {test₀ : Measure.Answer F} {z₀ z₁ z₂ : Z × Hub F}
  {m₀ m₁ : Msg F} {base₀ : ℕ}
variable {f₀ f₁ f₂ : Film F}
variable {cfg₀ : Settings F X} {idx idx₁ idx₂ : Index F} {pin : Union.Pin} {ac : Request F} {sc : Scan F X}

def sample (cfg : Settings F X) (s : Front.State F X) (v : Index F)
    (f d : Film F) (k : ℕ) : Scan F X :=
  ((cfg,v),(Front.dsu s,k),f,d)

structure Survey (g : Book R V A sens) (cfg : Settings F X) (s : Front.State F X)
    (v : Index F) (f d : Film F) (i k : ℕ) (a : Col F) (p : Atlas R V A) : Prop where
  read : Carries g f i a
  shape : Matches g cfg
  state : Fit g s
  prior : Past g p d i k a
  used : ∀ j ∈ g.zone, ignore cfg s v d j = true → p.key j = p.key (key d)
  live : Only R g.hue a (g.ink i)
  start : k ≤ g.weight i

namespace Survey
variable (e : Survey g cfg₀ s₀ idx f₀ f₁ i k a p)
include e

theorem span : Scan.span (sample cfg₀ s₀ idx f₀ f₁ k) = g.panel i :=
  e.shape.panel e.read

theorem size : Scan.limit (sample cfg₀ s₀ idx f₀ f₁ k) = k := by
  rw [Scan.limit,e.span];exact min_eq_left e.start

theorem test (v : l < g.weight i) :
    Scan.test sens (sample cfg₀ s₀ idx f₀ f₁ k,l) = true ↔
      ignore cfg₀ s₀ idx f₁ ((g.panel i).2 l) = false ∧ a ((g.panel i).2 l) ≠ 0 := by
  let j := (g.panel i).2 l
  have m : j ∈ g.zone := g.window.lists _ _ v
  have h : Scan.addr (sample cfg₀ s₀ idx f₀ f₁ k) l = j := by rw [Scan.addr,e.span]
  rw [Scan.test,Scan.eligible,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true']
  dsimp only [Scan.probeAt]
  rw [h]
  change (muted cfg₀.tall idx f₁ (Union.lead cfg₀.tall (Front.dsu s₀) j) = false ∧
    readAt (sens.value cfg₀.board) (address f₀) j ≠ 0) ↔ _
  rw [e.shape.board,e.read.read.panel _ m]
  have t : Union.lead cfg₀.tall (Front.dsu s₀) j = chief s₀ j := by
    rw [e.shape.depth e.state];rfl
  rw [t];rfl

theorem earlier : Scan.first sens (sample cfg₀ s₀ idx f₀ f₁ k) ≤ k :=
  (Scan.upper _ _).trans e.size.le

theorem scanned :
    Past g p f₁ i (Scan.first sens (sample cfg₀ s₀ idx f₀ f₁ k)) a := by
  intro l t u b
  rcases lt_or_ge l k with v|v
  · apply e.used _ (g.window.lists _ _ t)
    by_contra r
    have w := (e.test t).mpr ⟨Bool.eq_false_iff.mpr r,b⟩
    exact u.not_gt ((seek_spec (Scan.test sens) (sample cfg₀ s₀ idx f₀ f₁ k)
      (Scan.limit (sample cfg₀ s₀ idx f₀ f₁ k))).2 _ (e.size.symm ▸ v) w)
  exact e.prior _ t v b

theorem found (l : Scan.first sens (sample cfg₀ s₀ idx f₀ f₁ k) = u+1) :
    u < k ∧ u < g.weight i ∧
    ignore cfg₀ s₀ idx f₁ ((g.panel i).2 u) = false ∧ a ((g.panel i).2 u) ≠ 0 := by
  have y : u < k := l.ge.trans e.earlier
  let v := sample cfg₀ s₀ idx f₀ f₁ k
  have z := (seek_spec (Scan.test sens) v (Scan.limit v)).1
    (by change 0 < Scan.first sens v;rw [l];omega)
  have x := y.trans_le e.start
  rw [← Scan.first,l,Nat.add_sub_cancel] at z
  exact ⟨y,x,(e.test x).mp z⟩
end Survey

end Back
end NR15.WP
