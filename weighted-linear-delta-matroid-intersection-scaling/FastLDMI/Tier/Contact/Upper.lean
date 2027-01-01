import FastLDMI.Tier.Contact.Retain

/-! # Masked sweep of the large branches -/

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Tier.Contact
open Forced Visible Pass Arbor Traverse Stream Focus Polar Polar.Frontier Pulse MM MM.Schur Material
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


open TimeSplit

def upperRho (t : Policy) (F : Jobs V K k) (o : Adapt.Output K k m) : Rect K k m :=
  Matrix.of fun α => if high t F α then o.rho α else 0

def upperZone (t : Policy) (e : V ≃ Fin m) (F : Jobs V K k) : Zones k m :=
  fun α => if high t F α then Reform.zones e F α else fun _ => false

def scheme (t : Policy) (e : V ≃ Fin m) (F : Jobs V K k) (o : Adapt.Output K k m) :=
  Sweep.fans (upperRho t F o) (upperZone t e F)

theorem Sound.restricted (g : Sound z e D o) :
    Sweep.Local (scheme t e F o) (Reform.zones e F) := by
  intro α i h
  have a : o.rho α i = 0 := by
    by_contra p
    exact h ((Reform.zone_at ..).mpr (g.localRow α i p))
  by_cases x : high t F α <;> simp [scheme,Sweep.fans,upperRho,x,a]

theorem Sound.identity (g : Sound z e D o) (α : Fin k) :
    (scheme t e F o).rho α (o.hub α) = 0 := by
  by_cases x : high t F α <;> simp [scheme,Sweep.fans,upperRho,x,g.zero]

theorem upper_move (t : Policy) (e : V ≃ Fin m) (F : Jobs V K k)
    (o : Adapt.Output K k m) (α : Fin k) (A : Sq K m) :
    let L := Sweep.move (scheme t e F o) o.hub α
    Lᵀ * A * L = Pass.keep (high t F) (post o) α A := by
  dsimp only
  by_cases u : high t F α
  · rw [keep_true u]
    have b : (scheme t e F o).rho α = o.rho α := if_pos u
    simp only [Sweep.move,b,post,inverse]
  have a : Sweep.move (scheme t e F o) o.hub α = 1 := by
    ext i j
    simp [Sweep.move,scheme,Sweep.fans,upperRho,u,fork_cell,one_apply]
  rw [keep_false u,a,transpose_one,Matrix.one_mul,Matrix.mul_one,id]

theorem current (g : Sound z e D o) (a : Alt P) {U : Sweep.Tables K k m}
    (u : Sweep.Correct (scheme t e F o) o.hub (Reform.zones e F) P U) (h : n ≤ k) :
    Sweep.current P (scheme t e F o) U.rows n = Pass.up (Pass.keep (high t F) (post o)) n h P := by
  induction n with
  | zero => rw [Sweep.current_start,Pass.up_zero]
  | succ n ih =>
    let α : Fin k := ⟨n,h⟩
    rw [u.change a g.identity α,ih α.isLt.le,Pass.up_step _ α,upper_move]

theorem done_tiny (h : n ≤ k) (p : ∀ β : Fin k, tiny t F β → β.val < n)
    (o : Adapt.Output K k m) (A : Sq K m) :
    (chronology t e F o A k le_rfl).1 = Pass.up (Pass.keep (tiny t F) (post o)) n h A := by
  rw [fst_chronology]
  suffices ∀ l (v : l ≤ k), n ≤ l →
      Pass.up (Pass.keep (tiny t F) (post o)) l v A =
        Pass.up (Pass.keep (tiny t F) (post o)) n h A from this _ le_rfl h
  intro l v w
  induction l,w using Nat.le_induction with
  | base => rfl
  | succ l w ih =>
    let β : Fin k := ⟨l,v⟩
    have q : ¬tiny t F β := fun u => w.not_gt (p β u)
    rw [Pass.up_step _ β,keep_false q]
    exact ih _

end
end FastLDMI.Tier.Contact
