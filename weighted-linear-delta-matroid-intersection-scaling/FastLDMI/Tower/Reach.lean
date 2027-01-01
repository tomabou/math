import FastLDMI.Tower.Crown

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Tower
open Polar Arbor Unroll Isle
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {P Q : Input V K} {D C E : Finset V} {A B L N : Matrix V V K} {i j h : V}
  {n k t a z m M p u v : ℕ} {s : Fin k → Event V K} {o : Event V K}
  {w : Path P D s} {x y : Store V K} {f : V → K} {b : Bed V K}
  {r : V → Twig V K} {l : ℤ} {τ : Twig V K} {q : V → ℤ}
open Crossing Stash
variable {X Y Z : List (Stash.Trace V)} {e : Stash.Trace V}
open Ridge
variable {j₀ : Fin k} {c : Fin k → ℕ} {m₀ m₁ : ℕ}
open Small
open Motion Stability
variable {d : Motion.Decision V K} {α : ℤ} {μ : V → V}
variable  {G : Finset V}
variable {I : Finset V}
variable {J : Finset V} {F : V → List (Stash.Trace V)} {ρ : List (Event V K)}


/-- All earlier shears remain valid when an enclosing scope changes. -/
def Reach (E G : Finset V) (p : V → ℤ) (ρ : List (Event V K)) :=
  ∀ (q : V → ℤ) (l : ℤ), (∀ i ∈ G, q i = p i + l) →
    Ridge.Stack E ρ q (fun z => heat (ρ.map snap) (z-l))

theorem empty (E G : Finset V) (p : V → ℤ) : Reach (K:=K) E G p [] :=
  fun q _ _ => .nil q

theorem bound (v : Branch P (inside G) h q L l f b N)
    (s : G ⊆ E) (u : Tier.ShortRow (inside G) h l f b.q) :
    Shear.Legal E (stamp G h l f b) := by
  refine ⟨s,v.center,(if_pos (show h ∈ G from v.center)).trans v.ready.1,?_⟩
  exact fun _ r => by_contra fun j => r (if_neg j)

theorem extend {q' : V → ℤ} (v : Branch P (inside G) h q L l f b N)
    (s : G ⊆ E) (u : Tier.ShortRow (inside G) h l f b.q)
    (d : ∀ i ∈ G, q' i = q i + α) :
    Ridge.Leg E q' (stamp G h l f b) (b.q h+α-l) (b.q h+α-l+2*l) ∧
    ∀ i ∈ G, dropHub (stamp G h l f b) q' i = b.q i + (α-l) := by
  constructor
  · refine ⟨bound v s u,?_⟩
    intro i n k
    have p := (bound v s u).support i k
    change i ∈ G at p
    change i ≠ h at n
    have t : f i ≠ 0 := by simpa [stamp,p] using k
    have := u i p t
    have := v.ready.2 i p t
    rw [d i p,v.prices i p,if_neg n]
    omega
  intro i p
  simp only [dropHub,stamp,d _ p,v.prices i p]
  split <;> omega

theorem extend_stack (v : Branch P (inside G) h q L l f b N)
    (s : G ⊆ E) (u : Tier.ShortRow (inside G) h l f b.q) (t : Reach E G b.q ρ) :
    Reach E G q (stamp G h l f b :: ρ) := by
  intro q' α d
  have z := extend v s u d
  have k := Ridge.Stack.cons z.1 (t _ _ z.2)
  convert k using 1
  funext p
  simp only [List.map_cons,heat,snap,stamp,Parcel.bill]
  rw [show p-(α-l) = p-α+l by omega]
  split <;> split <;> first | rfl | omega

theorem Crown.reach (w : Crown C x o) (z : Forest P (inside C) x L)
    (g : Tier.Normal n .empty (inside C) x) (u : Fintype.card V < n)
    (s : o.scope ⊆ E) (t : Reach E o.scope o.low.q ρ) :
    Reach E o.scope x.q (o::ρ) := by
  have d := w.real z
  obtain ⟨l,f,b,r,k,e⟩ := w.fork
  rw [k] at d
  have p : o.low = b := congrArg Event.low e
  rw [p] at t
  cases d with
  | fork v _ =>
    conv => rhs; rw [e]
    exact extend_stack v s (w.short g u k) t


end
end FastLDMI.Tower
