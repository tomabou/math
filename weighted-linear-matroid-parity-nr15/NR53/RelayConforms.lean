import NR53.RelayBatch
import NR53.StackPop

/-! The data needed to identify the concrete clock script are the jump boundaries, the actual scan metadata, and the physical entries at those boundaries. Intermediate tables and flags need no decoding. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Alarm.Relay
open Finset
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k i j h r s t w c l : ℕ}
variable {u : Plan} {z : Banks} {P : Clocks} {K : Keys} {Q V : Axis}
  {a : Front.Drive F} {v : Held.Frame F} {g : Routing}
variable {x : Book} {d d' : Data} {q : Order} {p : Scan F} {r₀ : Jump} {y : State} {B : ℝ}
variable {b₀ : Initial} {ops : Mem Order} {board : Mem (Held.Frame F)} {ref : Mem (Front.Drive F)}
variable {b : Bool} {s₀ : Status}
open Front
variable {y₀ : Cabinet F} {Y : Finset ℕ} {M : Finset (Fin n)} {A : Fin n → Prop}
variable {N : ℕ}
variable {S : Status} {board₀ : Grid F}
open Skew Skew.Hubs Wedge
variable {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {P₀ : H → FamilyOut F (Fin n)}
variable {A A' : Twin (Mem ℤ)}
variable {raws : Mem (Grid F)} {m₀ n₀ : ℕ} {j₀ : ℕ}

inductive Script (u : Plan) (ops : Mem Order) (ref : Mem (Front.Drive F))
    (raws : Mem (Grid F)) : Cabinet F → Cache → ℕ → ℕ → ℕ → Prop
  | done {x : Cabinet F} {A : Cache} {i N : ℕ} (le : i ≤ N)
      (last : ∀ t, i ≤ t → t < N → ops t = skipOne) :
      Script u ops ref raws x A i N 0
  | more {x : Cabinet F} {A : Cache} {i j N k : ℕ} (step : 0 < leftTime x)
      (low : i ≤ j) (high : j+period u ≤ N)
      (gap : ∀ t, i ≤ t → t < j → ops t = skipOne)
      (directions : Copies u ops ref j A (armed x))
      (values : Between (armed x) (raws (j+(rows u+cols u))))
      (rest : Script u ops ref raws (hopBack x) (blockOf (armed x)).1 (j+period u) N k) :
      Script u ops ref raws x A i N (k+1)

theorem Script.traced (v : Script u ops ref raws y₀ A i N k) (e : shape u (armed y₀)) :
    Trace u ops ref y₀ i N k := by
  induction v with
  | done h p =>
    refine .done h (fun i l r => ?_)
    rw [p i l r];decide
  | @more x A i j N k pos l r g b d rest ih =>
    obtain ⟨q,s⟩ := b (rows u + cols u) (Nat.lt_succ_self _)
    rw [change_end] at q
    refine .more (j:=j+(rows u+cols u)) pos (by omega)
      (by unfold period at r;omega) (by rw [q];rfl) s ?_ (ih e)
    intro t a h
    by_cases m : t < j
    · rw [g _ a m]
      exact ⟨by decide,fun _ z => False.elim ((by decide : tag skipOne ≠ 1) z)⟩
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt m)
    have c := Nat.lt_of_add_lt_add_left h
    rw [(b t (Nat.lt_succ_of_lt c)).1,s]
    exact change_toward e A c

theorem Checked.join (e : Checked b₀ ops ref m₀ n₀ raws i j)
    (v : Checked b₀ ops ref m₀ n₀ raws j k) :
    Checked b₀ ops ref m₀ n₀ raws i k :=
  fun t l r => (lt_or_ge t j).elim (fun y => e t l y) (fun y => v t y r)

/-! All clock-side tests in a concrete script follow from one valid starting cabinet. Price, velocity and deadline are propagated, including through simultaneous openings. -/
theorem Script.conforms (q : Script (boot b₀).1 ops ref raws y₀ A i N k)
    (m : m₀ = rows (boot b₀).1)
    (d : Stacked R y₀ P₀) (e : Waiting (boot b₀).1 (model b₀ ops ref i) (armed y₀))
    (z : Same (boot b₀).1 (model b₀ ops ref i).2.1 (side A)) :
    Checked b₀ ops ref m₀ (n+1) raws i N := by
  induction q generalizing U H with
  | done h p =>
    exact (skip_many h p (by rw [e.1.1];omega)).2
  | @more x A i j N k pos l r g b v rest ih =>
    obtain ⟨a,c⟩ := skip_many (ref:=ref) (raws:=raws) (m₀:=m₀) (n₀:=n+1)
      l g (by rw [e.1.1];omega : 0 < rows (boot b₀).1)
    rw [← a] at e z
    classical
    let _ : Fintype H := Fintype.ofSurjective R.ofAxis (fun k => ⟨_,R.own k⟩)
    obtain ⟨w⟩ := d.inspect pos
    refine c.join ((b.safe e z w m v).join ?_)
    obtain ⟨y,t⟩ := replay_next w e A
    rw [← b.snap le_rfl] at y t
    exact ih w.next y t

theorem Script.checked (q : Script (boot b₀).1 ops ref raws y₀ clear 0 N k)
    (s : b₀ = starter (armed y₀)) (m : m₀ = rows (boot b₀).1) (d : Stacked R y₀ P₀) :
    Checked b₀ ops ref m₀ (n+1) raws 0 N := by
  subst b₀
  apply q.conforms m d (first_waiting _)
  intro b j _
  cases b <;> rfl

end NR53.Alarm.Relay
