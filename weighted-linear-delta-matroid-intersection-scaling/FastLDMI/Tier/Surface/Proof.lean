import FastLDMI.Tier.Surface.Cut

/-! # Keep the full serial intermediate tables only in the replay proof -/

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Tier.Surface
open Contact Forced Visible Pass Arbor Traverse Stream Focus Polar Polar.Frontier Pulse MM MM.Schur Material
open Emit (ordinal ordinal_len)
noncomputable section
variable {V K : Type} [DecidableEq V] [Fintype V] [Field K]
  {a b p q m n k H : ℕ} {x y : Traverse.State V K} {t : Policy}
  {r : Axis V} {s s' : Traverse.Entry V K} {e : V ≃ Fin m}
  {es : List (Traverse.Entry V K)} {F : Jobs V K k}
  {α β : Fin k} {i j h : Fin m} {u w : Fin n}
  {A B : Sq K (m+n)} {G L : Square K m k}
  {D : Finset (Fin m)} {Z : Finset V}
  {z : Route.Locus t F} {M : Sq K m} {R : Matrix V V K}
  {X Y : Square K m k} {W : Rect K k m}
  {o : Adapt.Output K k m} {s₀ : Adapt.Stage K m}
  {f : Fin m → K} {q₀ : Fin m → ℤ}
  {Y₀ Y₁ Y₂ P Q L₀ L₁ E₀ : Sq K m}
  {v : Visible.Inputs K m k} {c : Fin m → Prop} {J : Matrix (Fin m) (Fin m) (Option K)}


def ghost (t : Policy) (r : Axis V) (e : V ≃ Fin m) (D : Finset (Fin m)) (F : Jobs V K k)
    (o : Adapt.Output K k m) (v : Visible.Inputs K m k) : Reform.Archive K k m :=
  ⟨o,canonical o (Contact.initial t r e D F v) (Reform.zones e F),
    ideal t r e D F v.grid + v.leaf⟩

/-- Only the plan and the first-meeting matrix are exported to installation.
The other fields reuse references to the two arrays from the pivot. -/
def view (o : Adapt.Output K k m) (v : Visible.Inputs K m k) (A : Sq K m) :
    Pulse (Reform.Archive K k m) := do
  let q ← ref v.rows
  let Y ← ref v.leaf
  let L ← ref (Sweep.Tables.mk q Y A)
  ref (Reform.Archive.mk o L Y)

def Mirrors (x y : Reform.Archive K k m) :=
  x.plan = y.plan ∧ x.log.contacts = y.log.contacts

omit [Field K] [Fintype V] [DecidableEq V] in
theorem view_time (o : Adapt.Output K k m) (v : Visible.Inputs K m k) (A : Sq K m) :
    (view o v A).time = 7 := rfl

theorem trace (c : Visible.Correct z r e D R X v) (p : Route.Candidate z r e R X D)
    (g : History z e D v.rows o k) :
    Replay.Run z r e R X D (ghost t r e D F o v) v.rows :=
  ⟨p,c.projection,c.answers,⟨g.done,canonical_spec o _ (alt_neg c.projection.alt),rfl⟩⟩

variable {d : Bank} {ε C : ℝ} {u₀ M₀ : ℕ} [DecidableEq K]

def post (d : Bank) (H : ℕ) (t : Policy) (r : Axis V) (e : V ≃ Fin m)
    (D : Finset (Fin m)) (F : Jobs V K k) (o : Adapt.Output K k m)
    (v : Visible.Inputs K m k) := do
  let A ← contacts d H t r e D F o v
  view o v A

theorem post_spec (b : Regular t F) (c : Visible.Correct z r e D R X v)
    (g : History z e D v.rows o k) (w : Sweep.Regime d ε C H m u₀ M₀)
    (u : ∀ α, Packed e (F α)) (h : (upperZone t e F).Bounded H) (s : k ≤ m) :
    let p := post d H t r e D F o v
    Mirrors p.val (ghost t r e D F o v) ∧ p.time ≤ total C ε u₀ t e D F o + 8 := by
  obtain ⟨x,y⟩ := contacts_spec b c (sound g c.answers) w u h s
  simp only [post,bind_time,bind_val,x,view_time]
  exact ⟨⟨rfl,rfl⟩,by omega⟩

end
end FastLDMI.Tier.Surface
