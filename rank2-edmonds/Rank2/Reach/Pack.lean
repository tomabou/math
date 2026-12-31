import Rank2.Reach.Cubic

/-! Reading the bordered instance and starting the warm solver. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Reach
open Matrix Transfer Pencil Run Polynomial

variable {m d w : ℕ} {K I J : Type} [Field K]
variable {F : Type} [Field F] {A : Matrix Unit (Line m) K} {B : Matrix (Line m) (Line m) K}
  {D : Matrix (Line m) Unit K} {x y : Fin m → K}
local notation "T" => Line m
open Internal
open Code Elim
variable {G b h n p t r v : ℕ} [DecidableEq K] {g : Gauge K}
  {z : Fin d → K} {P Q : ℕ[X]}

abbrev Triple (m : ℕ) := Both (Mat Unit (Line m)) (Both (Mat (Line m) (Line m)) (Mat (Line m) Unit))
abbrev Ask (d m : ℕ) := Both (Point d) (Triple m)
abbrev Start (d m : ℕ) := SearchInput d (side m) (side m) m
abbrev Init (d m : ℕ) := Both (Point d) (Pack m)

def constantCode (m : ℕ) : Code (Triple m) (Rect (side m) (side m)) :=
  .matrix fun i j => match index m i,index m j with
    | .inl r,.inl c => .lit (decide (r=c))
    | .inl r,.inr c => .get (.seq .snd .snd) r c
    | _,_ => .lit false

def upCode (m : ℕ) : Code (Triple m) (Table (Fin m) (Rect (side m) 2)) :=
  .tab fun i => .matrix fun j u => match index m j with
    | .inl r => .sub (.lit false) (.get (.seq .snd .fst) r (i,u))
    | .inr p => .get .fst p (i,u)

def downCode (m : ℕ) : Code (Triple m) (Table (Fin m) (Rect 2 (side m))) :=
  .tab fun i => .matrix fun u j => match index m j with
    | .inl r => .lit (decide ((i,u)=r))
    | .inr _ => .lit false

def packCode (m : ℕ) : Code (Triple m) (Pack m) :=
  .pair (constantCode m) (.pair (upCode m) (downCode m))


theorem pack_ok (hw : Big m w) (ha : Low g h (Triple m) (A,B,D)) :
    Cost g (packCode m) (A,B,D) (pack A B D) (w+(w+w)) (h+5) := by
  have hd : Cost g (.snd : Code (Triple m) _) (A,B,D) (B,D) 0 h :=
    ⟨⟨rfl,le_rfl,Nat.zero_le _⟩,ha.2⟩
  have hf : Cost g (.fst : Code (Triple m) _) (A,B,D) A 0 h :=
    ⟨⟨rfl,le_rfl,Nat.zero_le _⟩,ha.1⟩
  have ht (j : Bool) := Cost.lit g (A:=Triple m) (A,B,D) j
  have hs := size_side m
  have hm := size_m m
  have h₁ : Cost g (constantCode m) (A,B,D) (pack A B D).1 w (h+5) := by
    refine Cost.weaken (Cost.matrix (w:=4) (fun i j => ?_))
      (area hw (size_fin m) (size_fin m) (by decide)) le_rfl
    simp only [pack,constB]
    cases index m i <;> cases index m j
    · rename_i r c
      simpa [Matrix.one_apply] using (ht (decide (r=c))).weaken
        (by decide : 1 ≤ 4) (by omega : 2 ≤ h+5)
    · exact (hd.right.cell _ _).weaken le_rfl (by omega)
    · exact (ht false).weaken (by decide) (by omega)
    · exact (ht false).weaken (by decide) (by omega)
  have h₂ : Cost g (upCode m) (A,B,D) (pack A B D).2.1 w (h+5) := by
    refine Cost.weaken (Cost.table (fun i => Cost.matrix (w:=6) (fun j u => ?_))) ?_ le_rfl
    · simp only [pack,up]
      cases index m j
      · rename_i r
        simpa using ((ht false).sub (hd.left.cell r (i,u))).weaken
          le_rfl (by omega : 2+h+3 ≤ h+5)
      · exact (hf.cell _ _).weaken (by decide) (by omega)
    · simp only [Fintype.card_fin,matCost]
      have hu := Nat.mul_le_mul hm hs
      have ht' := thin hw
      have := linear hw
      ring_nf at hu ht' this ⊢
      omega
  have h₃ : Cost g (downCode m) (A,B,D) (pack A B D).2.2 w (h+5) := by
    refine Cost.weaken (Cost.table (fun i => Cost.matrix (w:=1) (fun u j => ?_))) ?_ le_rfl
    · simp only [pack,down]
      cases index m j
      · rename_i r
        simpa [Matrix.one_apply] using (ht (decide ((i,u)=r))).weaken
          le_rfl (by omega : 2 ≤ h+5)
      · exact (ht false).weaken le_rfl (by omega)
    · simp only [Fintype.card_fin,matCost]
      have hu := Nat.mul_le_mul hm hs
      have ht' := thin hw
      have := linear hw
      ring_nf at hu ht' this ⊢
      omega
  exact (h₁.pair (h₂.pair h₃)).weaken le_rfl (by omega)


def origin (m : ℕ) (W : Wire) : Code W (Point m) := .tab fun _ => .lit false

theorem origin_ok {W : Wire} (hw : Big m w) (g : Gauge K) (x : W K) :
    Cost g (origin m W) x 0 w 2 := by
  refine Cost.weaken (Cost.table fun _ => Cost.lit g x false) ?_ le_rfl
  rw [Fintype.card_fin]
  have := linear hw
  have := size_m m
  omega

def beginCode (d m : ℕ) : Code (Init d m) (Start d m) :=
  .pair .fst (.pair .snd (.pair (.tab fun _ => .flag true) (origin m _)))

theorem begin_ok {a : Pack m K} (hw : Big m w) (hz : Stage.Bounded g h z)
    (ha : Low g h (Pack m) a) :
    Cost g (beginCode d m) (z,a) (z,a,Support.all m,0) (2*w) (h+2) := by
  have h₁ := Cost.fst (B:=Point d) (D:=Pack m) (g:=g) (h:=h) hz a
  have h₂ := Cost.snd (A:=Point d) z ha
  have h₃ : Cost g (.tab fun _ => .flag true : Code (Init d m) (Mask m))
      (z,a) (Support.all m) w 0 := by
    refine Cost.weaken (Cost.table fun _ => Cost.flag g (A:=Init d m) (z,a) true) ?_ le_rfl
    rw [Fintype.card_fin]
    have := linear hw
    have := size_m m
    omega
  exact (h₁.pair (h₂.pair (h₃.pair (origin_ok hw g _)))).weaken (by omega) (by omega)

abbrev Core (d m : ℕ) := Stage d (side m) (side m) m
abbrev Trial (d m : ℕ) := Both (Init d m) (Point m)
def query (q : Core d m) : Code (Ask d m) (Trial d m) :=
  .seq (.pair .fst (.seq .snd (packCode m))) (.pair .arg (.seq (beginCode d m) q))

def queryH (P : ℕ[X]) (d m h : ℕ) := h+7+P.eval (h+5+d+m+2)

theorem query_ok {q : Core d m} (hw : Big m w) (hq : Stage.Achieves q 2 0 t P)
    (hz : Stage.Alphabet g h z) (ha : Low g h (Triple m) (A,B,D)) :
    ∃ x, Cost g (query q) (z,A,B,D) ((z,pack A B D),x) (5*w+t) (queryH P d m h) ∧
      Stage.Close (pack A B D) (Support.all m) x 0 := by
  have hc := pack_ok hw ha
  have h₁ := Cost.fst (B:=Point d) (D:=Triple m) (g:=g) (h:=h) hz.2 (A,B,D)
  have h₂ := Cost.snd (A:=Point d) z ha
  have hstart := h₁.pair (h₂.seq hc)
  have h₃ : Low g (h+5) (Init d m) (z,pack A B D) := hstart.low.mono (by omega)
  have hb : Stage.Alphabet g (h+5) z := ⟨hz.1,h₃.1⟩
  have hn := begin_ok (a:=pack A B D) hw hb.2 hc.low
  have hi : InputBound g (h+5) (pack A B D) :=
    ⟨hc.low.1,fun i j => hc.low.2.1 j.1 i j.2,fun i j => hc.low.2.2 i.1 i.2 j⟩
  have h₄ : Stage.Bounded g 2 (0 : Fin m → K) := fun _ => height_zero g
  obtain ⟨x,hx,hx',he⟩ := hq K g _ 2 z _ _ _ hb hi h₄ (small_gap A B D)
  have hc' : Cost g q (z,pack A B D,Support.all m,0) x t (queryH P d m h) := by
    have : P.eval (h+5+d+m) ≤ P.eval (h+5+d+m+2) := eval_mono P (show h+5+d+m ≤ h+5+d+m+2 by omega)
    refine ⟨hx.weaken le_rfl (by unfold queryH; omega),?_⟩
    intro i
    exact (hx' i).trans (by unfold queryH; omega)
  exact ⟨x,(hstart.seq ((Cost.arg h₃).pair (hn.seq hc'))).weaken (by omega)
    (by unfold queryH; omega),he⟩

end Rank2.Reach
