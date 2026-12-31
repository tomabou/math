import Rank2.Device.Indices.Widths
import Rank2.OnlineMatrix.Scatter

/-!
Bounds on the actual keys and pivots of the online persistent tables.
`keys` is a proof device only, not an extra traversal of a table at runtime.
-/
set_option autoImplicit false

namespace Rank2.Device.Indices
open Online Online.Address

variable {I A : Type}

/-- Preorder list, including internal comparison pivots. -/
def keys : Tree A → List ℕ
  | .nil => []
  | .leaf j _ => [j]
  | .fork j l r => j :: keys l ++ keys r

theorem keys_put (t : Tree A) (i : ℕ) (v : A) :
    keys (t.put i v).val = keys t := by
  induction t with
  | nil | leaf => rfl
  | fork j l r hl hr =>
    rw [Tree.put]
    split <;> simp only [keys,hl,hr]

theorem keys_read (t : Tree A) (i : ℕ) (h : (t.read i).val.isSome) :
    i ∈ keys t := by
  induction t with
  | nil => contradiction
  | leaf j a =>
    by_cases e : i = j
    · simp [keys,e]
    simp [Tree.read,e,Run.step] at h
  | fork j l r hl hr =>
    simp only [keys,List.mem_append,List.mem_cons,Tree.read] at *
    split at h
    · exact Or.inl (Or.inr (hl h))
    · exact Or.inr (hr h)

theorem keys_length (t : Tree A) : (keys t).length < 2^t.depth := by
  induction t with
  | nil | leaf => simp only [keys,List.length_nil,List.length_cons,Tree.depth]; decide
  | fork j l r hl hr =>
    have h₁ := hl.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2)
      (le_max_left l.depth r.depth))
    have h₂ := hr.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2)
      (le_max_right l.depth r.depth))
    simp only [keys,List.length_append,List.length_cons,Tree.depth,pow_succ]
    omega

/-- Cardinality width is always controlled by tree depth. This assertion
does not require the store index to be the standard encoding. -/
theorem card_size [Fintype I] (s : Store I A) : (Fintype.card I).size ≤ s.tree.depth := by
  have h : Finset.univ.image s.index ⊆ (keys s.tree).toFinset := by
    intro k hk
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hk
    exact List.mem_toFinset.mpr (keys_read s.tree _ (s.full i))
  have hh := (Finset.card_le_card h).trans (List.toFinset_card_le _)
  rw [Finset.card_image_of_injective _ s.one,Finset.card_univ] at hh
  exact Nat.size_le.mpr (hh.trans_lt (keys_length s.tree))

/-- Only original keys occur at any leaf or pivot. -/
def Original (s : Store I A) : Prop := ∀ j ∈ keys s.tree, ∃ i, s.index i = j

def Fits (s : Store I A) (b : ℕ) : Prop :=
  (∀ i, (s.index i).size ≤ b) ∧ (∀ j ∈ keys s.tree, j.size ≤ b)

theorem Original.fits {s : Store I A} {b : ℕ} (hs : Original s)
    (h : ∀ i, (s.index i).size ≤ b) : Fits s b := by
  refine ⟨h,fun j hj => ?_⟩
  obtain ⟨i,rfl⟩ := hs j hj
  exact h i

theorem Fits.mono {s : Store I A} {b c : ℕ} (hs : Fits s b) (h : b ≤ c) :
    Fits s c := ⟨fun i => (hs.1 i).trans h, fun j hj => (hs.2 j hj).trans h⟩

theorem Fits.write {s : Store I A} {b : ℕ} (hs : Fits s b) (i : I) (v : A) :
    Fits (s.put i v).val b := by
  refine ⟨hs.1,?_⟩
  change ∀ j ∈ keys (s.tree.put _ _).val, _
  rw [keys_put]
  exact hs.2

theorem Fits.writes {s : Store I A} {b : ℕ} (hs : Fits s b) (l : List (I × A)) :
    Fits (l.foldl (fun t p => (t.put p.1 p.2).val) s) b := by
  induction l generalizing s with
  | nil => exact hs
  | cons p l ih => exact ih (hs.write p.1 p.2)

variable [Address I]

theorem keys_build (f : I → Run A) (d : ℕ) (l : List I) :
    ∀ j ∈ keys (buildTree f d l).val, ∃ i : I, key i = j := by
  induction d generalizing l with
  | zero => simp [buildTree,Run.step,keys]
  | succ d ih =>
    match l with
    | [] => simp [buildTree,Run.step,keys]
    | [i] =>
      intro k hk
      simp only [buildTree,keys,List.mem_singleton] at hk
      exact ⟨i,hk.symm⟩
    | i::j::xs =>
      intro k hk
      simp only [buildTree,keys,List.mem_append,List.mem_cons] at hk
      rcases hk with (hk|hk)|hk
      · exact ⟨_,hk.symm⟩
      · exact ih _ _ hk
      · exact ih _ _ hk

structure Standard (s : Store I A) : Prop where
  index : s.index = key
  original : Original s

namespace Standard
variable {s : Store I A}

theorem build (l : List I) (hs : Sorted l) (hall : ∀ i, i ∈ l) (f : I → Run A) :
    Standard (Store.build l hs hall f).val :=
  ⟨rfl,keys_build f _ l⟩

theorem collect [Listing I] (f : I → Run A) : Standard (Listing.collect f).val :=
  build _ (Listing.sorted (I:=I)) Listing.all f

theorem scatter (u : Ordinal.Names I) (f : Fin u.n → Run A) :
    Standard (u.scatter f).val := by
  refine ⟨rfl,fun j hj => ?_⟩
  obtain ⟨i,hi⟩ := @keys_build _ _ u.keys f (u.positions.val.length+1) u.positions.val j hj
  exact ⟨u.atPos i,hi⟩

theorem write (hs : Standard s) (i : I) (v : A) : Standard (s.put i v).val := by
  refine ⟨hs.index,fun j hj => ?_⟩
  change j ∈ keys (s.tree.put _ _).val at hj
  rw [keys_put] at hj
  exact hs.original j hj

theorem writes (hs : Standard s) (l : List (I × A)) :
    Standard (l.foldl (fun t p => (t.put p.1 p.2).val) s) := by
  induction l generalizing s with
  | nil => exact hs
  | cons p l ih => exact ih (hs.write p.1 p.2)

theorem bits (hs : Standard s) : Fits s (span I).size := by
  apply hs.original.fits
  rw [hs.index]
  exact key_size

theorem dense [Fintype I] (hs : Standard s) (h : Dense I) :
    Fits s s.tree.depth :=
  hs.bits.mono ((congrArg Nat.size h).le.trans (card_size s))

theorem sparse [Fintype I] (hs : Standard s) (u : ℕ)
    (h : span I ≤ (Fintype.card I + 1)*u) :
    Fits s (s.tree.depth+1+u.size) := by
  apply hs.bits.mono
  exact (Nat.size_le_size h).trans ((mul_size _ _).trans
    (Nat.add_le_add_right ((succ_size _).trans (Nat.add_le_add_right (card_size s) _)) _))

theorem by_shape {b n : ℕ} (hs : Standard s) (h : Shape b I inferInstance n)
    (hb : 0 < b) : Fits s (n*b) :=
  hs.bits.mono (h.width hb).2

theorem represented {K : Type} {B : Wire} {N : ℕ}
    [Fintype I] {t : Store I (Storage B K)} {u : I → B K}
    (ht : Standard t) (hi : Dense I) (hr : Rep N (Table I B) t u) :
    Fits t (limit N) :=
  (ht.dense hi).mono hr.1

end Standard

/-- Representation alone cannot control the number of bits. The example
is an arbitrary store, not one of the standard constructors. -/
theorem depth_alone (n : ℕ) :
    ∃ t : Store Unit Unit, Rep (K:=Unit) 0 (Table Unit (Addr Unit)) t (fun _ => ()) ∧
      t.tree.depth = 1 ∧ ¬ Fits t n := by
  let t : Store Unit Unit :=
    ⟨fun _ => 2^n, fun _ _ _ => Subsingleton.elim .., .leaf (2^n) (),
      fun _ => by simp [Tree.read, Run.step]⟩
  refine ⟨t,⟨?_,fun i => Subsingleton.elim ..⟩,rfl,fun h => ?_⟩
  · change 1 ≤ limit 0
    unfold limit
    omega
  · have ht : (2^n : ℕ).size ≤ n := h.1 ()
    rw [Nat.size_pow] at ht
    omega

end Rank2.Device.Indices
