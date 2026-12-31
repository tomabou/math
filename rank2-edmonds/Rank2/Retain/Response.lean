import Rank2.Retain.Clear

/-! Bound the symbolic rank by the number of groups and records which
were not tested successfully in this pass. -/

set_option autoImplicit false
noncomputable section
namespace Rank2.Local
open Matrix Transfer Pencil Reach Run Polynomial
open Internal (Supported Mid)
variable {m d w : ℕ} {K I J : Type} [Field K]
variable {F : Type} [Field F] {A : Matrix I (Line m) K} {B : Mid m K} {D : Matrix (Line m) J K}
    {x y : Fin m → K} {P Q S U : Finset (Fin m)} {i j : Fin m}
    {v u a b : Line m → K} {e r : Line m} {c : K} {n k p q : ℕ}
local notation "T" => Line m

open History
variable {α β γ : Fin 2} {g : Gauge K} {h h' : ℕ} {l l' : Log m K} {H : Flat m K}
  {C : Route m} {t : Eqn m K} {o : Policy m} {U₀ : Cover m}
open Finset
open scoped Classical
variable {s : Shelf m k} {f f' : Jobs m}
variable {E E' : Finset (Line m)} {G : Area m} {φ : K →+* F} {uF : Line m → F}

variable [Fintype I] [Fintype J]

theorem covered (hl : Clean g h B D l) (ha : ∀ i, l.flat.In (A.row i))
    (hg : ∀ j ∈ G, ∃ S, Clear B D l E j S) :
    Large.response A B D univ ≤ 2*(l.flat.toRoute.groups \ G).card + E.card := by
  have hw : ∀ j, ∃ S, j ∈ G → Clear B D l E j S := by
    intro j
    by_cases hj : j ∈ G
    · obtain ⟨S,hS⟩ := hg _ hj
      exact ⟨S,fun _ => hS⟩
    exact ⟨∅,fun h => (hj h).elim⟩
  choose Q hQ using hw
  let rows := l.flat.retain G
  let M (j : Fin m) := B * proj (Q j) K
  let Z := normals l E
  have hz (i : Fin m) : rows i * Z = 0 := by
    by_cases hi : i ∈ G
    · simp only [rows,Flat.retain,hi,ite_true]
      exact mul_normals hl (fun α => hl.valid.axis (i,α)) E
    · simp [rows,Flat.retain,hi]
  have ht := Large.reach_specialized (Large.boolSet univ) (0 : Fin m → K)
    (M:=M) (C₀:=fun _ => B) (C:=B) (N:=D) (L:=A) (J₀:=(0 : Mid m K))
    (P:=fun _ => (0 : Mid m K)) hz (by simp)
  dsimp only at ht
  specialize ht (by
    intro j
    by_cases hj : j ∈ G
    · simp only [rows,Flat.retain,hj,ite_true];exact (hQ j hj).pass hl
    · simp [rows,Flat.retain,hj,Matrix.map_zero _ (map_zero _)]) (by
    intro j
    by_cases hj : j ∈ G
    · simp only [rows,Flat.retain,hj,ite_true];exact (hQ j hj).zero hl
    · simp [rows,Flat.retain,hj,Matrix.map_zero _ (map_zero _)])
  have hu : A * Z = 0 := mul_normals hl ha E
  rw [hu,Matrix.rank_zero,Matrix.rank_zero] at ht
  change (Large.pile rows).rank + Z.rank + Large.response A B D univ ≤ _ at ht
  have hh : l.flat.matrix.rank ≤ (Large.pile rows).rank + 2*(l.flat.toRoute.groups \ G).card :=
    Flat.retain_loss hl.valid G
  have hh' : (normals l ∅).rank ≤ Z.rank + E.card := normals_loss l E
  have := hl.full
  omega


def Tight (k : ℕ) (B : Mid m K) (D : Matrix T J K) (l : Log m K) (f : Jobs m) :=
  ∃ G : Area m, (l.flat.toRoute.groups \ G).card ≤ m / k^2 + f.used.card ∧
    ∀ j ∈ G, ∃ S, Clear B D l f.skip j S

theorem Tight.bound (ht : Tight k B D l f) (hl : Clean g h B D l)
    (ha : ∀ i, l.flat.In (A.row i)) (hf : f.Valid k B D l) :
    Large.response A B D univ ≤ 2 * (m / k^2) + 5*f.requests.length := by
  obtain ⟨G,hG,hg⟩ := ht
  have := hf.2.2.1
  have := hf.2.2.2.1
  have := covered hl ha hg
  omega

end Rank2.Local

