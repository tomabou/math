import NR15.Line.Seal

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


def Level.value (d : Level M) (i : ℕ) (v : Vector F) : Col F :=
  if i < d.cut then A i else cap d.cut (vec v)

def value (d : Level M) (x : Head F) := d.value (ticket x) (col x)

structure Letter (d : Level M) (p : Atlas R V A) (x : Head F) (a : Col F) : Prop where
  small : ticket x < M.tickets
  named : name x = d.key (ticket x)
  kind : WP.kind x = M.ink (ticket x)
  before : ticket x < d.cut → ticket x ∈ V ∧ A (ticket x) = a
  after : d.cut ≤ ticket x → Shown (col x) d.cut a
  live : Present R a
  pure : Only R M.hue a (M.ink (ticket x))
  low : Short R a d.cut
  agree : p.Agrees (name x) a

namespace Letter
variable (vv : Letter D₀ p x₁ a)
include vv

theorem later (w : p.Next q) : Letter D₀ q x₁ a :=
  {vv with agree := vv.agree.later w}

theorem number : name x₁ < M.names := vv.named ▸ D₀.lt vv.small

theorem active : ¬p.Fresh (name x₁) := active_key vv.agree vv.live

theorem eval : value D₀ x₁ = a := by
  rw [value,Level.value]
  split
  next h => exact (vv.before h).2
  next h => exact (vv.after (not_lt.mp h)).eq

theorem indexed : Short R a (ticket x₁) := by
  rcases lt_or_ge (ticket x₁) D₀.cut with z|z
  · obtain ⟨u,r⟩ := vv.before z
    rw [← r];exact short_old M.dag u
  exact vv.low.up z

theorem form : D₀.token (ticket x₁) (col x₁) = x₁ :=
  (D₀.token_eq x₁ vv.named rfl vv.kind).symm

theorem real (h : ticket x₁ < D₀.cut) : name x₁ = ticket x₁ :=
  vv.named.trans (Level.real h)
end Letter

def stub (M : Model R V A) (i : ℕ) : Head F := ((i,i),M.ink i,empty F)

theorem old_letter (d : Level M) (p : Atlas R V A) (v : i ∈ V) (h : i < d.cut) :
    Letter d p (stub M i) (A i) :=
  ⟨M.small i v,(Level.real h).symm,rfl,fun _ => ⟨v,rfl⟩,
    fun z => (h.not_ge z).elim,M.dag.live _ v,M.mono _ v,(short_old M.dag v).up h.le,p.agrees v⟩

structure Granted (d : Level M) (q : Atlas R V A) (T : Caps) (x : Head F) : Prop where
  paid : d.cut ≤ ticket x → M.charged T (ticket x)
  rich : d.cut ≤ ticket x → kind x = true → M.sufficient q T (name x)

theorem grant_real (e : ticket x₁ < D₀.cut) : Granted D₀ q T x₁ :=
  ⟨fun t => (e.not_ge t).elim,fun t => (e.not_ge t).elim⟩

theorem grant_all (e : M.charged T (ticket x₁)) (w : M.sufficient q T (name x₁)) :
    Granted D₀ q T x₁ :=
  ⟨fun _ => e,fun _ _ => w⟩

theorem granted (v : Letter D₀ p x₁ a) (w : Granted D₀ q T x₁)
    (b : M.bank q T) (_t : M.allow q T (name x₁))
    (l : i ∈ V) (u : q.key (name x₁) = q.key i)
    (k : i < ticket x₁) :
    M.charged T (ticket x₁) ∨ ticket x₁ ∉ leaders V M.old := by
  by_cases f : ticket x₁ ∈ leaders V M.old
  · left
    rcases lt_or_ge (ticket x₁) D₀.cut with z|z
    · rw [v.real z] at u;exact Patron.funds b _ f _ l u k
    exact w.paid z
  exact .inr f

end Line
end NR15.WP
