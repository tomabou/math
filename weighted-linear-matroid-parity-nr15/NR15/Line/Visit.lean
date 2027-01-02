import NR15.Line.Close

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

structure Visit (J : Zone D₀ X) (g : Front.Book R V A sens) (box : Station D₀ Z Y)
    (s : Front.State F X) (d : Film F) (b : Col F) (i j k : ℕ)
    (w : Point M Y) (root : ℕ) (L : List (Action F)) : Prop where
  atPoint : At J g box root L w
  sync : Front.Sync g s w.map
  pending : Pending J w.map (box.log w.base) d b
  member : idOf d ∈ g.domain
  spares : Spares J g s w i
  place : j ∈ g.zone
  small : j < i
  boss : chief s j = k
  new : muted J.cfg.tall w.row d k = false

structure Visited (J : Zone D₀ X) (g : Front.Book R V A sens)
    (box : Station D₀ Z Y) (d : Film F) (b : Col F) (i j : ℕ)
    (w t : Point M Y) (root : ℕ) (L : List (Action F)) (n : ℕ) : Prop where
  ready : At J g box root L t
  saved : Saved J t.map (box.log t.base) d b
  tied : t.map.key j = t.map.key (key d)
  motion : ∀ u, j < u → Motion J box w t u
  paid : ∀ o T, t.map.Next o → M.bank o T → box.Safe o T w.base →
    M.allow o T (key d) → Deferred J o T d →
    box.Safe o T t.base ∧
    n*M.scale + purse J g box o T t + 20*M.scale ≤
      purse J g box o T w + liftFee J (box.log w.base) (idOf d)

structure Found (J : Zone D₀ X) (g : Front.Book R V A sens)
    (box : Station D₀ Z Y) (d : Film F) (c b : Col F) (j : ℕ)
    (w : Point M Y) (q : Atlas R V A) (n : ℕ) : Prop where
  next : w.map.Next q
  agree : q.Agrees j c
  paid : ∀ o T, q.Next o → M.bank o T → box.Safe o T w.base →
    M.prize T j c b → Deferred J o T d →
    n*M.scale + 20*M.scale + frozen J T w.row (j+1) ≤ purse J g box o T w + liftFee J (box.log w.base) (idOf d)

def Excursion (J : Zone D₀ X) (g : Front.Book R V A sens)
    (chan : Channel F Z) (box : Station D₀ Z Y) (tariff : Rate (Back.State F X))
    (s : Front.State F X) (d : Film F) (b : Col F) (i j k : ℕ)
    (w : Point M Y) (root : ℕ) (L : List (Action F)) (deck : Deck F) (l : List (Job F)) :=
  (∃ t n, March sens J tariff chan box deck w (go J s w.row d k l) t l n ∧
    Visited J g box d b i j w t root L n) ∨
  (∃ q n c, Strike sens J tariff chan box deck w (go J s w.row d k l) q root L c b n ∧
    Found J g box d c b j w q n)

namespace Visit
variable (vs : Visit J g box s₀ f₁ b i j k w₀ root L)
include vs

theorem low : k ≤ j := vs.boss ▸ vs.sync.fit.heads.low _ (Front.Book.index vs.place)
theorem lt : k < i := vs.low.trans_lt vs.small
theorem early : k < g.hi := vs.low.trans_lt (mem_pane.mp vs.place).2.2
theorem chief : Front.Chief g s₀ k :=
  vs.boss ▸ vs.sync.fit.chief (Front.Book.index vs.place)
theorem real : k ∈ V := (g.genuine _ vs.chief.mem vs.early).1
theorem old (m : Match J g) : k ∈ leaders V M.old :=
  m.old ▸ vs.chief.old vs.sync.fit vs.early
theorem tag : g.tag k = k := (g.halt _ vs.real vs.early).1
theorem eq : g.val k = A k := (g.halt _ vs.real vs.early).2.2
theorem link : w₀.map.key j = w₀.map.key (g.tag k) := vs.boss ▸ row_name vs.sync vs.place
theorem same : w₀.map.key j = w₀.map.key k := by rw [vs.link,vs.tag]
theorem lower (m : Match J g) : D₀.cut ≤ j := m.lo ▸ (mem_pane.mp vs.place).2.1

theorem start (m : Match J g) (h : active w₀.row k = false) :
    Trip J g box s₀ (J.cfg.old k) f₁ (g.val k) b k (J.cfg.initial k) w₀ root L := by
  have r := m.shape.old vs.chief.mem vs.early
  refine ⟨vs.atPoint,vs.sync,r,g.mono _ r.mem,Front.Book.small r.mem,g.below _ r.mem,g.live _ r.mem,
    Past.start m.shape vs.sync.fit vs.chief vs.early,?_,vs.pending,vs.member,
    vs.spares _ vs.chief vs.early vs.lt h,h,fun j c y x => vs.spares j c y (x.trans vs.lt)⟩
  unfold Settings.initial Settings.width
  rw [m.shape.panel r];split <;> first | exact Nat.zero_le _ | exact le_rfl
end Visit

end Line
end NR15.WP
