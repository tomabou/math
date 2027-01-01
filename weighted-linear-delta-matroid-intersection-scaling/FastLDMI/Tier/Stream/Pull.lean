import FastLDMI.Tier.Stream.Program

/-! # Simultaneous pullback over every open packet -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Stream
open Polar Arbor Traverse Pulse
noncomputable section
variable {V K : Type} [DecidableEq V] [Fintype V] [Field K]
  {P P₀ : Book V K} {M N A : Polar.Change V K} {Y Z : Bin V K}
  {i j h : V} {l : ℤ} {f : V → K} {B : Bed V K} {c : V → Twig V K}
  {a b p q : ℕ} {x y : State V K} {t : Policy} {z : Traverse.View V K}
  {r : Axis V} {D : Disk V K} {v : Batch.Frame V K} {s : Entry V K}
  {es : List (Entry V K)}

open MM MM.Schur Polar.Frontier
variable {m n k H : ℕ} {e : V ≃ Fin m} {u w : Fin n}
  {G : Sq K (m+n)} {xs ys : Material.Program K (m+n)}

open Material

variable {F : Jobs V K k} {i₀ j₀ : Fin k}


def activeAt (F : Jobs V K k) (i : Fin k) : Finset (Fin (k+k)) :=
  activate (F i) (left i) (right i) ∅

def mandatory (F : Jobs V K k) (j : ℕ) :=
  (Stream.setOf k j).biUnion (activeAt F)

def chain (e : V ≃ Fin m) (F : Jobs V K k) :
    (j : ℕ) → j ≤ k → Polar.Change (Fin m) K
  | 0,_ => 1
  | j+1,h => motion e (F ⟨j,h⟩) * chain e F j (Nat.le_of_succ_le h)

section
omit [DecidableEq V] [Fintype V] [Field K]

theorem mandatory_zero (F : Jobs V K k) : mandatory F 0 = ∅ := by simp [mandatory,set_zero]

theorem mandatory_step (F : Jobs V K k) (i : Fin k) :
    mandatory F (i.val+1) = activeAt F i ∪ mandatory F i.val := by
  rw [mandatory,set_step,biUnion_insert,mandatory]

theorem activeAt_cases (F : Jobs V K k) (i : Fin k) {a : Fin (k+k)} (u : a ∈ activeAt F i) :
    a = left i ∨ a = right i := by
  rw [activeAt,activate] at u
  split at u
  · contradiction
  simpa [or_comm] using u

theorem activate_eq (F : Jobs V K k) (i : Fin k) (E : Finset (Fin (k+k))) :
    activate (F i) (left i) (right i) E = activeAt F i ∪ E := by
  unfold activeAt activate
  cases (F i).frame <;> ext <;> simp

end

theorem split_slots (i j : Fin k) : left i ≠ right j := by
  intro q
  have a := congrArg Fin.val q
  simp only [left,right,Fin.val_castAdd,Fin.val_natAdd] at a
  omega

theorem left_inj : Function.Injective (left : Fin k → Fin (k+k)) :=
  fun _ _ e => Fin.ext (congrArg (fun i : Fin (k+k) => i.val) e)

theorem right_inj : Function.Injective (right : Fin k → Fin (k+k)) :=
  fun _ _ e => Fin.ext (Nat.add_left_cancel (congrArg Fin.val e))

theorem apart {i j : Fin k} (d : j < i) :
    left j ≠ left i ∧ left j ≠ right i ∧ right j ≠ left i ∧ right j ≠ right i :=
  ⟨fun e => d.ne (left_inj e),split_slots _ _,Ne.symm (split_slots _ _),fun e => d.ne (right_inj e)⟩

omit [DecidableEq V] [Field K] in
theorem mandatory_card (F : Jobs V K k) (j : ℕ) :
    (mandatory F j).card ≤ 2*∑ i ∈ Stream.setOf k j, (F i).charge.1 := by
  rw [Finset.mul_sum]
  refine (card_biUnion_le).trans (sum_le_sum ?_)
  intro i _
  rw [activeAt,activate,Entry.charge]
  cases (F i).frame with
  | none => simp
  | some v =>
    simp only [insert_empty_eq]
    refine (card_insert_le ..).trans ?_
    rw [card_singleton]
    omega

abbrev Square (K : Type) (m k : ℕ) := Sq K (GridSize m k)
def Reserve (G : Square K m k) (E : Finset (Fin (k+k))) (j : ℕ) :=
  ∀ i : Fin k, i.val < j →
    left i ∉ E ∧ right i ∉ E ∧
    FreeAt (Pending.decode G) (left i) ∧ FreeAt (Pending.decode G) (right i)

variable {Z₀ : Square K m k} {E : Finset (Fin (k+k))} {T : Polar.Change (Fin m) K}

theorem reserve_step (r : Axis V) (e : V ≃ Fin m) (i : Fin k) (a : Good (F i))
    (d : Reserve Z₀ E (i.val+1)) :
    Reserve (applyList Z₀ (slice r e F i)) (activeAt F i ∪ E) i.val := by
  intro j h
  obtain ⟨x,y,z,g⟩ := d j (by omega)
  obtain ⟨l,p,t,u⟩ := apart (show j < i from h)
  refine ⟨?_,?_,tick_free r e a z l p,tick_free r e a g t u⟩
  · intro b
    exact (activeAt_cases F i ((Finset.mem_union.mp b).resolve_right x)).elim l p
  intro b
  exact (activeAt_cases F i ((Finset.mem_union.mp b).resolve_right y)).elim t u

theorem chain_pull (r : Axis V) (e : V ≃ Fin m) (F : Jobs V K k) (a : ∀ i, Good (F i))
    (j : ℕ) (h : j ≤ k) (g : Pull (Pending.decode Z₀) E T) (z : Reserve Z₀ E j) :
    Pull (Pending.decode (applyList Z₀ (body r e F j h))) (mandatory F j ∪ E)
      (T * chain e F j h) := by
  induction j generalizing Z₀ E T with
  | zero =>
    rw [body,mandatory_zero,empty_union,chain,Matrix.mul_one]
    exact g
  | succ j ih =>
    let i : Fin k := ⟨j,h⟩
    obtain ⟨d,y,_,v⟩ := z i (Nat.lt_succ_self _)
    have u : right i ∉ insert (left i) E := by
      simp [Ne.symm (split_slots i i),y]
    have p := (tick_pull r e (a i) g d u v).1
    rw [activate_eq F i] at p
    have t := ih (Nat.le_of_succ_le h) p (reserve_step r e i (a i) z)
    rw [body,Pending.apply_append,mandatory_step F i,chain,
      ← Matrix.mul_assoc,union_comm (activeAt F i),union_assoc]
    exact t

end
end FastLDMI.Tier.Stream
