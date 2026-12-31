import Rank2.Internal.Packed

/-! The packing algorithm maintains a count and an array of vertices.
The proof certifies that every dynamic write uses an in-range index. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Cut.Packing

abbrev Source (m : ℕ) := Both (Track m) (Mask m)
abbrev Output (m : ℕ) := Both Index (Track m)
abbrev Context (m : ℕ) := Both (Source m) (Output m)

variable {m k : ℕ} {A : Type} [Monoid A] {G : Web (Fin m) A}
    {p : Priority G} {x y : Fin m} {S : Set (Fin m)} {σ f : Fin m → Fin m}
    {K : Type} [Field K] [DecidableEq K] {g : Gauge K}

def step (i : Fin m) : Code (Context m) (Output m) :=
  let v : SelectV (Context m) m := Code.atIdx (.seq .fst .fst) i
  let n : Code (Context m) Index := .seq .snd .fst
  .cond (.read (.seq .fst .snd) v)
    (.pair (.plus n (.number 1)) (.write (.seq .snd .snd) (.bounded n i) v)) .snd

def pack (m : ℕ) : (k : ℕ) → k ≤ m → Code (Source m) (Output m)
  | 0,_ => .pair (.number 0) (identity m)
  | k+1,h => .keep (pack m k (by omega)) (step ⟨k,h⟩)

theorem step_ok (g : Gauge K) (ho : Ordered p σ) (i : Fin m)
    (hf : Sorted p (before p S i.val) f) :
    ∃ f', Sorted p (before p S (i.val+1)) f' ∧
      Cost g (step i) ((σ,included S),(before p S i.val).ncard,f)
        ((before p S (i.val+1)).ncard,f') 11 0 := by
  let n := (before p S i.val).ncard
  let z : Context m K := ((σ,included S),n,f)
  have hs := Peek.fst (A := Source m) (B := Output m) g (σ,included S) (n,f)
  have ht := Peek.snd (A := Source m) (B := Output m) g (σ,included S) (n,f)
  have hv := (hs.left.cost (low_track g σ)).get i
  have hc := read_mask (hs.right.cost (low_mask g S)) hv
  have hn := ht.left.cost (h := 0) trivial
  have hq := ht.right.cost (low_track g f)
  rw [before_step ho]
  by_cases hx : σ i ∈ S
  · rw [ite_eq_left ((mem_included S _).mpr hx)]
    have he : σ i ∉ before p S i.val := fun hh => (ho i).not_lt hh.2
    have hw := hq.set (hn.bounded i (slots_lt he)) hv
    have ha := hn.plus (Cost.number g (A := Context m) z 1)
    refine ⟨_,hf.add he (fun y hy => hy.2.trans_eq (ho i).symm),?_⟩
    rw [Set.ncard_insert_of_notMem he]
    exact hc.pos hx (ha.pair hw)
  rw [ite_eq_right ((mem_included S _).not.mpr hx)]
  exact ⟨f,hf,hc.neg hx ((ht.cost (h := 0) ⟨trivial,low_track g f⟩).weaken
    (w := 0) (W := 7) (by decide) le_rfl)⟩

theorem pack_ok (g : Gauge K) (ho : Ordered p σ) (S : Set (Fin m)) (k : ℕ) (hk : k ≤ m) :
    ∃ f, Sorted p (before p S k) f ∧
      Cost g (pack m k hk) (σ,included S) ((before p S k).ncard,f) (1+3*m+11*k) 0 := by
  induction k with
  | zero =>
    rw [pack,show before p S 0 = ∅ by ext; simp [before],Set.ncard_empty]
    exact ⟨id,Sorted.empty p,((Cost.number g (A := Source m) (σ,included S) 0).pair
      (identity_ok g (D := Source m) (σ,included S) m)).weaken (by omega) le_rfl⟩
  | succ k ih =>
    obtain ⟨f,hf,hc⟩ := ih (by omega)
    obtain ⟨f',hf',ht⟩ := step_ok g ho ⟨k,hk⟩ hf
    rw [pack]
    exact ⟨f',hf',(hc.keep ht).weaken (by omega) le_rfl⟩

theorem sorted (g : Gauge K) (ho : Ordered p σ) (S : Set (Fin m)) :
    ∃ f, Sorted p S f ∧ Cost g (pack m m le_rfl) (σ,included S) (S.ncard,f) (1+14*m) 0 := by
  have hh := pack_ok g ho S m le_rfl
  rw [before_all ho] at hh
  simpa only [show 1+3*m+11*m = 1+14*m by omega] using hh

end Rank2.Internal.Cut.Packing

