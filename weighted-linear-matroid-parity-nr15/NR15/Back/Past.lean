import NR15.Back.Quota
import NR15.Back.Seek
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

def chief (s : Front.State F X) (j : ℕ) := Front.minId s j
def ignore (cfg : Settings F X) (s : Front.State F X) (r : Index F) (d : Film F) (j : ℕ) :=
  muted cfg.tall r d (chief s j)

def Past (g : Book R V A sens) (p : Atlas R V A) (d : Film F) (i k : ℕ) (a : Col F) :=
  Beyond (g.panel i) k a p.key (key d)

theorem Past.later (x : Past g p f₀ i k a) (t : p.Next q) : Past g q f₀ i k a :=
  Beyond.adjust x (fun _ => t.link)

theorem Past.all (f : Film F) (p : Atlas R V A) (i : ℕ) (a : Col F) (g : Book R V A sens) :
    Past g p f i (g.weight i) a := beyond_all _ _ _ _

theorem Past.off (x : Short R a g.lo) : Past g p f₀ i k a := by
  intro j t _ w
  have y := mem_pane.mp (g.window.lists _ j t)
  exact False.elim (w (x _ y.1 y.2.1))

theorem Past.start (v : Matches g cfg₀) (t : Fit g s₀) (b : Chief g s₀ i)
    (d : i < g.hi) : Past g p f₀ i (cfg₀.initial i) (g.val i) := by
  have w := v.old b.mem d
  rw [Settings.initial,v.equal i (g.genuine _ b.mem d).1 d]
  split
  next u =>
    have m := g.ending _ b.mem (b.original t)
    rw [u] at m
    exact Past.off (m.absent (g.below _ b.mem))
  rw [Settings.width,v.panel w]
  exact Past.all _ _ _ _ _

theorem Past.skip (x : Past g p f₀ i (k+1) a)
    (h : p.key ((g.panel i).2 k) = p.key (key f₀)) : Past g p f₀ i k a := by
  intro j t l q
  rcases l.eq_or_lt with rfl|l
  · exact h
  exact x _ t l q

theorem Past.cut (x : Past g p f₀ i k a) (ca : Only R g.hue a (g.ink i))
    (e : Short R a g.hi)
    (u : g.lo ≤ j) (t : ∀ l < k, (g.panel i).2 l < j) :
    ∀ z ∈ R, z ∉ (p.group (key f₀)).part → a z = cap j a z := by
  intro z h n
  rw [cap]
  split
  · rfl
  next v =>
    by_contra w
    have b : z ∈ g.zone :=
      mem_pane.mpr ⟨h,u.trans (not_lt.mp v),e.index h w⟩
    obtain ⟨m,l,y⟩ := (g.window.columns ca).2.2 _ b w
    change (g.panel i).2 m = z at y
    have r : k ≤ m := le_of_not_gt fun e => v (y ▸ t _ e)
    exact n (Atlas.mem_iff.mpr ⟨g.window.sub b,y ▸ x _ l r (by rw [y];exact w)⟩)

theorem Past.final (x : Past g p f₀ i 0 a) (ca : Only R g.hue a (g.ink i))
    (e : Short R a g.hi) :
    ∀ z ∈ R, z ∉ (p.group (key f₀)).part → a z = cap g.lo a z :=
  x.cut ca e le_rfl (fun _ t => False.elim ((Nat.not_lt_zero _) t))

theorem Past.fork (x : Past g p f₀ i (k+1) a) (ca : Only R g.hue a (g.ink i))
    (e : Short R a g.hi) (h : k < g.weight i) (m : (g.panel i).2 k = j) :
    ∀ z ∈ R, z ∉ (p.group (key f₀)).part → a z = cap (j+1) a z := by
  subst j
  apply x.cut ca e ((mem_pane.mp (g.window.lists _ _ h)).2.1.trans (Nat.le_succ _))
  intro y hy
  rcases (Nat.le_of_lt_succ hy).eq_or_lt with rfl|v
  · exact Nat.lt_succ_self _
  exact Nat.lt_succ_of_lt (g.window.sorted _ y k v h)

end Back
end NR15.WP
