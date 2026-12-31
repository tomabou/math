import Rank2.Internal.Forward

/-! Reverse pass. Either extend the current component by a
predecessor or start the next one at maximum finishing time. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Cut.Scc

abbrev Region (m : ℕ) := Both (Both (Mask m) (Mask m)) (Both (AddrV m) (Track m))
abbrev Sweep (m : ℕ) := Both (Edges m) (Clock m)
abbrev Batch (m : ℕ) := Both (Sweep m) (Region m)
abbrev Selected (m : ℕ) := Both (Batch m) (Both (Best m) (Best m))

variable {m k : ℕ} {r : Fin m → ℕ} {U F : Set (Fin m)} {o x y a : Fin m} {b d : Bool}
    {E : Fin m → Fin m → Prop} {K : Type} [Field K] [DecidableEq K] {g : Gauge K}
    {f : Fin m → Fin m}

def region (U F : Set (Fin m)) (a : Fin m) (f : Fin m → Fin m) : Region m K :=
  ((included U,included F),a,f)

def options (o : Fin m) : Code (Batch m) (Both (Best m) (Best m)) :=
  let r : Code (Batch m) (Clock m) := .seq .fst .snd
  let S : Code (Batch m) (Both (Mask m) (Mask m)) := .seq .snd .fst
  let U := S.seq .fst
  let F := S.seq .snd
  let I := Code.tab (fun i => Frag.both (U.atIdx i) (F.atIdx i))
  .pair (.seq (.pair r I) (best o m le_rfl)) (.seq (.pair r U) (best o m le_rfl))

theorem options_ok (g : Gauge K) (E : Fin m → Fin m → Prop)
    (r : Fin m → ℕ) (o a : Fin m) (U F : Set (Fin m)) (f : Fin m → Fin m) :
    ∃ b x d y, Chosen r (U ∩ F) b x ∧ Chosen r U d y ∧ Cost g (options o)
      ((bits E,r),region U F a f) ((b,x),d,y) (4+40*m) 0 := by
  have h := Peek.fst (A := Sweep m) (B := Region m) g (bits E,r) (region U F a f)
  have h' := Peek.snd (A := Sweep m) (B := Region m) g (bits E,r) (region U F a f)
  have hr := h.right.cost (h := 0) (fun _ => trivial)
  have hu := h'.left.left.cost (low_mask g U)
  have hf := h'.left.right.cost (low_mask g F)
  have hi := tab_mask (S := U ∩ F) (fun i => (at_mask hu i).both (at_mask hf i))
  obtain ⟨b,x,hx,h₁⟩ := choose_ok g r (U ∩ F) o
  obtain ⟨d,y,hy,h₂⟩ := choose_ok g r U o
  exact ⟨b,x,d,y,hx,hy,(((hr.pair hi).seq h₁).pair ((hr.pair hu).seq h₂)).weaken
    (by omega) le_rfl⟩

def extend (m : ℕ) : Code (Selected m) (Region m) :=
  let e : Code (Selected m) (Edges m) := .seq (.seq .fst .fst) .fst
  let h : Code (Selected m) (Region m) := .seq .fst .snd
  let U := (h.seq .fst).seq .fst
  let F := (h.seq .fst).seq .snd
  let a := (h.seq .snd).seq .fst
  let f := (h.seq .snd).seq .snd
  let x : SelectV (Selected m) m := .seq (.seq .snd .fst) .snd
  let y : SelectV (Selected m) m := .seq (.seq .snd .snd) .snd
  .cond (.seq (.seq .snd .fst) .fst)
    (.pair (.pair (.write U x (.flag false))
      (.tab (fun i => Frag.either (F.atIdx i) (.read (e.atIdx i) x))))
      (.pair a (.write f x a)))
    (.pair (.pair (.write U y (.flag false)) (.tab (fun i => .read (e.atIdx i) y)))
      (.pair y (.write f y y)))

theorem extend_ok (g : Gauge K) (h : Process E r U F a f) (hr : Sequence E r) (hn : U.Nonempty)
    (hx : Chosen r (U ∩ F) b x) (hy : Chosen r U d y) :
    ∃ U' F' a' f', Process E r U' F' a' f' ∧ U'.ncard+1 = U.ncard ∧
      Cost g (extend m) (((bits E,r),region U F a f),(b,x),d,y) (region U' F' a' f') (9*m+4) 0 := by
  let v : Selected m K := (((bits E,r),region U F a f),(b,x),d,y)
  have h₁ := Peek.fst (A := Batch m) (B := Both (Best m) (Best m))
    g ((bits E,r),region U F a f) ((b,x),d,y)
  have h₂ := Peek.snd (A := Batch m) (B := Both (Best m) (Best m))
    g ((bits E,r),region U F a f) ((b,x),d,y)
  have he := h₁.left.left.cost (h := 0) (fun _ _ => trivial)
  have hu := h₁.right.left.left.cost (low_mask g U)
  have hf := h₁.right.left.right.cost (low_mask g F)
  have ha := h₁.right.right.left.cost (h := 0) trivial
  have hl := h₁.right.right.right.cost (low_track g f)
  have hX := h₂.left.right.cost (h := 0) trivial
  have hY := h₂.right.right.cost (h := 0) trivial
  have hb := Tests.make (h₂.left.left.cost (h := 0) trivial) (show b = true ↔ b = true from Iff.rfl)
  have hno := Cost.flag g (A := Selected m) v false
  cases b
  · have hn' : ∀ i ∈ U, i ∉ F := fun i hi hf' => by
      have hh : i ∈ U ∩ F := ⟨hi,hf'⟩
      rw [hx.2 rfl] at hh; exact hh
    have hd : d = true := by
      cases d
      · rw [hy.2 rfl] at hn; simp at hn
      · rfl
    have hm := hu.set hY hno
    change Cost (A := Selected m) (B := Mask m) g _ _ (Function.update (included U) y false) _ _ at hm
    rw [erase_mask] at hm
    have ht := tab_mask (S := {z | E z y}) (fun i =>
      Tests.make ((he.get i).read hY) (mem_included {u | E i u} y))
    have hv := (hm.pair ht).pair (hY.pair (hl.set hY hY))
    exact ⟨_,_,_,_,h.restart hr hn' (hy.1 hd),drop_card (hy.1 hd).1,
      (hb.neg (by decide) hv).weaken (by omega) le_rfl⟩
  · have hh := (hx.1 rfl).1
    have hm := hu.set hX hno
    change Cost (A := Selected m) (B := Mask m) g _ _ (Function.update (included U) x false) _ _ at hm
    rw [erase_mask] at hm
    have ht := tab_mask (S := F ∪ {z | E z x}) (fun i => (at_mask hf i).either
      (Tests.make ((he.get i).read hX) (mem_included {u | E i u} x)))
    have hv := (hm.pair ht).pair (ha.pair (hl.set hX ha))
    exact ⟨_,_,_,_,h.step hh.1 hh.2,drop_card hh.1,(hb.pos rfl hv).weaken (by omega) le_rfl⟩

end Rank2.Internal.Cut.Scc

