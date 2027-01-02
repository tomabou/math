import NR15.WP.Bypass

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

namespace Front
open WP.Union

open Stack
variable {s₀ s₁ s₂ : State F X} {job : Job F} {w₀ : Word F X} {d₁ : Queue F} {m₀ : Msg F}
  {result : Measure.Answer F} {l₀ l₁ l₂ : List (Job F)}

variable {mode : Mode X} {ρ K : ℝ} {bound : Rate (State F X)}
  {y₁ y₂ : Z × Hub F}

variable {g : Book R V A sens} {u₀ u₁ u₂ : ℕ}
open Measure (row reverse trim secondVal)
def coin (g : Book R V A sens) (i : ℕ) := g.amt + 1 + g.weight i
def stock (g : Book R V A sens) (s : State F X) := ∑ i ∈ standing g s, coin g i
def used (g : Book R V A sens) (s t : State F X) := stock g s - stock g t

theorem Advance.stock (e : Advance g s₀ s₁ u) : Front.stock g s₁ ≤ Front.stock g s₀ :=
  sum_le_sum_of_subset e.sub

theorem Advance.invoice (e : Advance g s₀ s₁ u) :
    used g s₀ s₁ = ∑ i ∈ standing g s₀ \ standing g s₁, coin g i :=
  (Nat.sub_eq_of_eq_add (sum_sdiff e.sub).symm)

theorem Advance.pays (e : Advance g s₀ s₁ u) (h : Chief g s₀ i) (n : minId s₁ i ≠ i) :
    coin g i ≤ used g s₀ s₁ := by
  rw [e.invoice]
  exact single_le_sum (f:=coin g) (fun _ _ => Nat.zero_le _)
    (mem_sdiff.mpr ⟨(Chief.equiv e.start).mp h,
      fun z => n ((Chief.equiv e.finish).mpr z).fixed⟩)

theorem Advance.bill (e : Advance g s₀ s₁ u) (f : Advance g s₁ s₂ k) :
    used g s₀ s₂ = used g s₀ s₁ + used g s₁ s₂ := by
  have x := e.stock; have y := f.stock
  unfold used; omega

theorem Order.bill (v : Order g s₀ i j)
    (e : Advance g s₀ s₁ (upper s₀ i j)) :
    used g s₀ s₁ + coin g (upper s₀ i j) ≤ used g s₀ (finish s₀ s₁ i j) := by
  have h := v.top
  have l := v.bot
  have t := v.start.lt
  have m := Advance.link e.finish h.mem l.mem (Nat.lt_succ_self _)
    (Nat.lt_succ_of_lt t)
  have k := (closed e h l t).2.2.1
  unfold finish
  rw [e.bill m]
  exact Nat.add_le_add_left (m.pays (e.sealed h le_rfl) k.ne) _

theorem Order.high (v : Order g s₀ i j) (e : Chief g s₀ j) (l : i < j) :
    upper s₀ i j = j := by
  rw [upper,e.fixed,max_eq_right ((v.fit.heads.low _ v.a).trans l.le)]

def Sponsored (g : Book R V A sens) (T : Caps) :=
  ∀ i ∈ g.domain, g.hi ≤ i → i ∈ T (g.ink i)

theorem retired_paid (e : Sync g s₁ p) (v : Fit g s₀) (w : Sponsored g T)
    (t : p.Next q) (h : Funds q g.old g.color T)
    (m : i ∈ standing g s₀ \ standing g s₁) : i ∈ T (g.ink i) := by
  obtain ⟨a,b⟩ := mem_sdiff.mp m
  have z := (Chief.equiv v).mpr a
  rcases lt_or_ge i g.hi with u|u
  · have r := e.fit.heads.low _ z.mem
    have x := e.fit.present _ z.mem
    have d : minId s₁ i < i :=
      r.lt_of_ne fun eq => b ((Chief.equiv e.fit).mp ⟨z.mem,eq⟩)
    obtain ⟨_,y,k,_⟩ := g.genuine _ z.mem u
    obtain ⟨l,s,_⟩ := g.genuine _ x (r.trans_lt u)
    have p₀ := t.link (e.equal _ z.mem)
    change q.key (name (g.file _).1) = q.key (name (g.file _).1) at p₀
    rw [y,s] at p₀
    rw [Book.ink,k]
    exact h _ (z.old v u) _ l p₀.symm d
  exact w _ z.mem u

end Front
end NR15.WP
