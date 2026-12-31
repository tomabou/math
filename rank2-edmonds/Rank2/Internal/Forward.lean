import Rank2.Internal.Dfs

/-! Two passes over all state transitions of the first traversal,
indexed by time rather than by a recursive list of DFS children.
Every transition costs linear work, including the stack scan. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Cut.Scc

variable {m k : ℕ} {r : Fin m → ℕ} {S F : Set (Fin m)} {o x y : Fin m} {b d : Bool}
    {E : Fin m → Fin m → Prop} {K : Type} [Field K] [DecidableEq K] {g : Gauge K}

def tick (m k : ℕ) : Code (WithNext m) (State m) :=
  let a : Code (WithNext m) (State m) := .seq (.seq .fst .fst) .snd
  let r := a.seq .fst
  let S := (a.seq .snd).seq .fst
  let F := (a.seq .snd).seq .snd
  let x : SelectV (WithNext m) m := .seq (.seq .fst .snd) .snd
  let y : SelectV (WithNext m) m := .seq .snd .snd
  .cond (.seq .snd .fst)
    (.pair (.write r y (.number k)) (.pair (.write S y (.flag true)) F))
    (.pair (.write r x (.number k)) (.pair S (.write F x (.flag true))))

theorem tick_ok (g : Gauge K) (h : History E S F r k) (hk : k < 2*m)
    (ht : Chosen r (S \ F) b x) (hd : Chosen r (candidates E S b x) d y) :
    ∃ S' F' r', History E S' F' r' (k+1) ∧ Cost g (tick m k)
      (((bits E,state r S F),b,x),d,y) (state r' S' F') 5 0 := by
  let v : WithNext m K := (((bits E,state r S F),b,x),d,y)
  have hp := Peek.fst (A := WithTop m) (B := Best m) g ((bits E,state r S F),b,x) (d,y)
  have hq := Peek.snd (A := WithTop m) (B := Best m) g ((bits E,state r S F),b,x) (d,y)
  have hr := hp.left.right.left.cost (h := 0) (fun _ => trivial)
  have hs := hp.left.right.right.left.cost (low_mask g S)
  have hf := hp.left.right.right.right.cost (low_mask g F)
  have hx := hp.right.right.cost (h := 0) trivial
  have hy := hq.right.cost (h := 0) trivial
  have hb := Tests.make (hq.left.cost (h := 0) trivial) (show d = true ↔ d = true from Iff.rfl)
  have hk' := Cost.number g (A := WithNext m) v k
  have hv := Cost.flag g (A := WithNext m) v true
  cases d
  · have hm := hf.set hx hv
    change Cost (A := WithNext m) (B := Mask m) g _ _ (Function.update (included F) x true) _ _ at hm
    rw [write_mask] at hm
    exact ⟨_,_,_,h.less hk ht hd,hb.neg (by decide) ((hr.set hx hk').pair (hs.pair hm))⟩
  · have hm := hs.set hy hv
    change Cost (A := WithNext m) (B := Mask m) g _ _ (Function.update (included S) y true) _ _ at hm
    rw [write_mask] at hm
    exact ⟨_,_,_,h.more hk ht hd,hb.pos rfl ((hr.set hy hk').pair (hm.pair hf))⟩

def forward (o : Fin m) : ℕ → Code (Edges m) (State m)
  | 0 => .pair (.tab (fun _ => .number 0)) (.pair (emptyMask m) (emptyMask m))
  | k+1 => .keep (forward o k) (.keep (top o) (.keep (pick o) (tick m k)))

theorem forward_ok (g : Gauge K) (E : Fin m → Fin m → Prop) (o : Fin m)
    (k : ℕ) (hk : k ≤ 2*m) :
    ∃ S F r, History E S F r k ∧
      Cost g (forward o k) (bits E) (state r S F) (9*m+k*(9+57*m)) 0 := by
  induction k with
  | zero =>
    have h₁ := Cost.table (I := Fin m) (B := Index) (v := fun _ => 0)
      (fun _ => Cost.number g (A := Edges m) (bits E) 0)
    rw [Fintype.card_fin] at h₁
    have h₂ := empty_ok g (D := Edges m) (bits E) m
    rw [forward]
    exact ⟨_,_,_,History.empty E,(h₁.pair (h₂.pair h₂)).weaken (by omega) le_rfl⟩
  | succ k ih =>
    obtain ⟨S,F,r,hh,hc⟩ := ih (by omega)
    obtain ⟨b,x,hb,ht⟩ := top_ok g o E r S F
    obtain ⟨d,y,hd,hp⟩ := pick_ok g o E r S F b x
    obtain ⟨S',F',r',hh',hc'⟩ := tick_ok g hh hk hb hd
    rw [forward,Nat.succ_mul k]
    exact ⟨S',F',r',hh',(hc.keep (ht.keep (hp.keep hc'))).weaken (by omega) le_rfl⟩

def clock (o : Fin m) : Code (Edges m) (Clock m) := .seq (forward o (2*m)) .fst
def clockW (m : ℕ) := 9*m+(2*m)*(9+57*m)

theorem clock_ok (g : Gauge K) (E : Fin m → Fin m → Prop) (o : Fin m) :
    ∃ r, Sequence E r ∧ Cost g (clock o) (bits E) r (clockW m) 0 := by
  obtain ⟨S,F,r,hh,hc⟩ := forward_ok g E o (2*m) le_rfl
  exact ⟨r,hh.done,hc.left⟩

end Rank2.Internal.Cut.Scc

