import FastLDMI.Ridge.Adjust

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Ridge
open Arbor Polar Unroll Shear Pulse Parcel Spool
noncomputable section
variable {V K W : Type} [Fintype V] [DecidableEq V] [Field K]
  [Fintype W] [DecidableEq W] {C U D : Finset V} {i j : V} {A : Matrix V W K}
  {a n d k t z m h l β : ℕ} {v : Axis V} {w : Axis W}
  {T : MM.Seed} {P : Input V K} {s : Fin k → Event V K} {o : Event V K} 
  {r : List (Event V K)} {q q' : V → ℤ} {f g : ℤ → ℕ} {x y : ℤ}
  {M R p : ℕ} {Z : List (Move V K)} {b : Bool} {u : Fin k} {L : Unroll.Path P U s}
open Crossing
variable {J : Finset (Fin k)} {c : Fin k → ℕ}

def tape (s : Fin k → Event V K) (J : Finset (Fin k)) :=
  (J.sort (· ≥ ·)).map s

@[simp] theorem tape_length : (tape s J).length = J.card := by simp [tape]

theorem tape_cons (d : ∀ a ∈ J, a < u) :
    tape s (insert u J) = s u :: tape s J := by
  rw [tape,sort_insert (· ≥ ·) (fun _ e => (d _ e).le)
    (fun e => lt_irrefl _ (d _ e)),List.map_cons]; rfl

def load (s : Fin k → Event V K) (i : V) (J : Finset (Fin k)) (x p : ℤ) :=
  (overlap s i (p+x) J).card

theorem load_insert (d : u ∉ J) :
    load s i (insert u J) x =
      fun p => bill (Crossing.start s i u - x) (Crossing.start s i u - x + 2*(s u).len) p +
        load s i J x p := by
  funext p
  unfold load overlap Parcel.bill
  rw [filter_insert]
  split
  next y =>
    rw [if_pos (by omega),card_insert_of_notMem (fun b => d (mem_filter.mp b).1),add_comm]
  next y => rw [if_neg (by omega),zero_add]

@[simp] theorem mem_window_iff : u ∈ window s i l h ↔
    l ≤ u.val ∧ u.val < h ∧ i ∈ (s u).scope := by simp [window]

theorem win_step (d : l ≤ u.val) :
    window s i l (u.val+1) =
      if i ∈ (s u).scope then insert u (window s i l u.val) else window s i l u.val := by
  ext b
  by_cases p : b = u
  · subst b; split <;> simp [*,d]
  have e := Fin.val_ne_of_ne p
  split <;> simp [p,show b.val < u.val+1 ↔ b.val < u.val by omega]

theorem win_prev (d : u ∈ window s i l h) : u.val < h :=
  (mem_window_iff.mp d).2.1

theorem window_stack (t : Short s) (b : l ≤ h) (e : h ≤ k)
    (z : Near L i h x q) (d : ∀ a ∈ window s i l h, (s a).scope ⊆ C) :
    Stack C (tape s (window s i l h)) q (load s i (window s i l h) x) := by
  induction h,b using Nat.le_induction generalizing q with
  | base =>
    rw [show window s i l l = ∅ by ext; simp;omega]
    simpa [load,overlap,tape] using Stack.nil (K:=K) (C:=C) q
  | succ h b ih =>
    let a : Fin k := ⟨h,e⟩
    have d₀ : ∀ u ∈ window s i l h, (s u).scope ⊆ C := by
      intro u y
      obtain ⟨y,r,c⟩ := mem_window_iff.mp y
      exact d u (mem_window_iff.mpr ⟨y,by omega,c⟩)
    rw [win_step (u:=a) b]
    split
    next v =>
      have t₀ : ∀ u ∈ window s i l a.val, u < a := fun _ y => win_prev y
      rw [tape_cons t₀,load_insert (fun y => lt_irrefl _ (t₀ _ y))]
      exact .cons (z.leg v t (d a (mem_window_iff.mpr ⟨b,by exact Nat.lt_succ_self _,v⟩)))
        (ih (by omega) (z.prev v) d₀)
    next v => exact ih (by omega) (z.off v) d₀

end
end FastLDMI.Ridge
