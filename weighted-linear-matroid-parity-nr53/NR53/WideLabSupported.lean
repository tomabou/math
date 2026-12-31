import NR53.WideLabSupply
import NR53.OrbitSlim

/-! Only the old stack directory and the original state constraints are needed for a numerical call. The implementation computes the square-root window from the supplied height. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys.Uncut.Timeline.Track.Wide
open Finset Front Front.Archive
open Front.Archive.Wide
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ} {Q : I → ℕ}
variable {J : Issuer F} {a : Track F} {z : I → X} {d : Seed F}
  {A : Mem (Event F)} {info : Mem (ℕ × ℕ)}
variable {S : I → Track F} {D : I → Seed F} {R : I → RunData F}
  {L : I → ℕ} {δ : ℝ}
open Cruise.Streaming (Ready)
variable {U : ℕ} {B : I → ℕ} {time : ℕ → ℕ → ℝ} {delay : ℕ → ℕ}
variable {n m₀ N₀ s₀ : ℕ} {x : Cabinet F} {f : RankedGrid F}
  {X₀ : I → Cabinet F} {V : I → RankedGrid F} {n₁ K₁ N₁ s₁ : I → ℕ}

structure Supported (n : ℕ) (x : Cabinet F) (d : Seed F) (m U : ℕ) : Prop where
  clean : Clean n (thin x).2
  count : Phys.Reader.Collect.mass n (Phys.Roll.layer x) ≤ 10*U
  sparse : Extra.LowInk x n m
  init : Primitive d n (thin x).2
  fits : Front.Archive.Wide.capacity d ≤ 10000*U*m

theorem supported (h : Supported a.wide a.start d a.high U) (v : Selected J a)
    (w : a.window = a.high.sqrt) (l : a.cols ≤ U) : Bounded a J d U :=
  ⟨⟨v,h.sparse,w,l,h.count,h.clean⟩,h.init,h.fits⟩

theorem Service.height_le (s : Service J δ time delay)
    (h : Padding x.1.1.1.1.1.2 n m₀ N₀ s₀) (l : N₀ ≤ U) :
    (m₀:ℝ) ≤ time m₀ U := by
  have p : 0 < m₀ := by have := h.rows;omega
  exact (Nat.cast_le.mpr (Nat.le_mul_of_pos_right _ (p.trans_le (h.fit.trans l)))).trans
    (s.floor m₀ U p (h.fit.trans l))

theorem Service.window (s : Service J δ time delay)
    (o : ∀ i, Padding (X₀ i).1.1.1.1.1.2 (n₁ i) (K₁ i) (N₁ i) (s₁ i))
    (l : ∀ i, N₁ i ≤ B i) (V : I → RankedGrid F) :
    Paid F (fun i => arguments (X₀ i) (n₁ i) (K₁ i) (N₁ i) (s₁ i) (V i))
      (fun i => arguments (X₀ i) (n₁ i) (K₁ i) (N₁ i) (K₁ i).sqrt (V i))
      (fun i => time (K₁ i) (B i)) := by
  let T := fun i => time (K₁ i) (B i)
  have c (i) : (K₁ i:ℝ) ≤ T i := s.height_le (x:=X₀ i) (o i) (l i)
  have h : Budget T := fun i => (Nat.one_le_cast.mpr (by have := (o i).rows;omega)).trans (c i)
  have u := Paid.input (F:=F)
    (a:=fun i => arguments (X₀ i) (n₁ i) (K₁ i) (N₁ i) (s₁ i) (V i)) (T:=T)
  have w := u.fst.fst.fst.seq (Ordinary.Route.SquareRoot.paid_sqrt F K₁ h c)
  exact (u.fst.fst.pair (u.fst.snd.fst.pair w)).pair u.snd

/-! For a prepared state, choose the complete mathematical track, then run the uniform numerical program on its launch data. The program receives neither the track witness nor its proof. -/
theorem Service.commit (s : Service J δ time delay) (u : 0 < δ)
    (h : ∀ i, Extra.Prepared (n₁ i) (X₀ i) (V i))
    (o : ∀ i, Padding (X₀ i).1.1.1.1.1.2 (n₁ i) (K₁ i) (N₁ i) (s₁ i))
    (r : ∀ i, Supported (n₁ i) (X₀ i) (D i) (K₁ i) (B i))
    (l : ∀ i, N₁ i ≤ B i) :
    ∃ Y : I → Extra.Answer F,
      Paced F (fun i => (arguments (X₀ i) (n₁ i) (K₁ i) (N₁ i) (s₁ i) (V i),D i)) Y
        (fun i => time (K₁ i) (B i)) (fun i => delay (B i)) ∧
      ∀ i, ∃ C b, Completed (n:=n₁ i) C b (X₀ i) (Y i) := by
  have witness (i : I) : ∃ k Q,
      let a := track (X₀ i) (n₁ i) (K₁ i) (N₁ i) (K₁ i).sqrt k Q (V i).1 (V i).2
      Selected J a ∧ ∃ C b, Completed (n:=n₁ i) C b (X₀ i) a.reportAtEnd := by
    obtain ⟨U,H,inst,D,R,P,A,root,C,M,a,b,q,y,v⟩ := h i
    obtain ⟨k,Q,w,z⟩ := Extra.brief_completed_counted J (Extra.root_padding (o i)) a b q y v
    exact ⟨k,Q,w,_,_,z⟩
  choose k Q w using witness
  let Y := fun i => track (X₀ i) (n₁ i) (K₁ i) (N₁ i) (K₁ i).sqrt (k i) (Q i) (V i).1 (V i).2
  have e : ∀ i, Bounded (Y i) J (D i) (B i) :=
    fun i => supported (a:=Y i) (r i) (w i).1 rfl (l i)
  have z := s.window (X₀:=X₀) o l V
  exact ⟨fun i => (Y i).reportAtEnd,
    ((Paid.input.fst.seq z).pair Paid.input.snd).paced _ |>.seq (s.run u e),fun i => (w i).2⟩

/-! The trial attaches auxiliary rows before launching the numerical routine. The attach and read costs are both covered by height times ambient width. -/
theorem Service.trial (s : Service J δ time delay) (u : 0 < δ)
    (h : ∀ i, Extra.Prepared (n₁ i) (X₀ i) (V i))
    (o : ∀ i, Padding (X₀ i).1.1.1.1.1.2 (n₁ i) (K₁ i) (N₁ i) (s₁ i))
    (r : ∀ i, Supported (n₁ i) (X₀ i) (D i) (K₁ i) (B i))
    (l : ∀ i, N₁ i ≤ B i) (g : ∀ i, Extra.Space (X₀ i) (K₁ i)) (L : I → ℕ) :
    Paced F (fun i => (Extra.test (X₀ i) (n₁ i) (K₁ i) (N₁ i) (s₁ i) (V i) (L i),D i))
      (fun i => verdict (X₀ i) (L i))
      (fun i => time (K₁ i) (B i)) (fun i => delay (B i)) := by
  let W := fun i => (Extra.augment (n₁ i) (X₀ i) (V i).1,(V i).2)
  have witness (i : I) : ∃ k Q,
      let a := track (X₀ i) (n₁ i) (K₁ i) (N₁ i) (K₁ i).sqrt k Q (W i).1 (W i).2
      Selected J a ∧ Extra.Auxiliary (n₁ i) (conclude (X₀ i)) a.unload := by
    obtain ⟨U,H,inst,D,R,P,A,root,C,M,a,b,q,y,v⟩ := h i
    obtain ⟨k,Q,w,_,z⟩ := Extra.brief_extend_counted J (Extra.root_padding (o i)) a b q y v (g i)
    exact ⟨k,Q,w,z⟩
  choose k Q w using witness
  let Y := fun i => track (X₀ i) (n₁ i) (K₁ i) (N₁ i) (K₁ i).sqrt (k i) (Q i) (W i).1 (W i).2
  have e : ∀ i, Bounded (Y i) J (D i) (B i) :=
    fun i => supported (a:=Y i) (r i) (w i).1 rfl (l i)
  have z := s.window (X₀:=X₀) o l W
  have a := Extra.paid_attach (x₅:=X₀) (K₅:=K₁) (N₅:=N₁) (s₅:=s₁) (n₅:=n₁)
    (L₅:=L) (f₅:=V) (fun i => s.area (e i) (g i))
  have y := (a.fst.seq z).pair a.snd
  exact ((Paid.input.fst.seq y).pair Paid.input.snd).paced _ |>.seq
    (s.test u e (fun i => (w i).2) g L)

end NR53.Phys.Uncut.Timeline.Track.Wide
