import NR15.Root.MdCarried
import NR15.Root.MdFace
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Court
open NR53 NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Deferred.Ledger
open NR53.Phys NR53.Repair NR53.Repair.Actual NR53.Postorder
open Matrix Finset NR15.Compact NR15.Root.Slice NR15.Run
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n d N H Q b a M t u k q r : ℕ} {L : Set (Fin n)}
  {K : Matrix (Fin (span n)) (Fin (span n)) F}
  {G : Matrix (Fin n) (Fin n) F} {i j : Fin n} {x y : Fin (span n)}
  {V : Grid F} {m B R b₀ : Mem Bool}
  {κ : Replace.Packet F} {μ : Fin n → Prop}
  {D : Postorder.Split.Table} {p₀ : Mem ℕ}
  {ι : Type*} {S : ι → ℝ} {δ : ℝ}
local notation "dark" => Bands.colors n b₀
local notation "lit" => Bands.colors (span n) B
local notation "orig" => original n


def broad (A : Matrix (Fin n) (Fin n) F) : Matrix (Fin (span n)) (Fin (span n)) F :=
  Matrix.of fun x y => if u : x.val < n then
    if v : y.val < n then A ⟨x.val,u⟩ ⟨y.val,v⟩ else 0
    else if x = y then 1 else 0

@[simp] theorem broad_in (G : Matrix (Fin n) (Fin n) F) (i j : Fin n) :
    broad G (original n i) (original n j) = G i j := by
  rw [broad, Matrix.of_apply,dite_eq_left (show (original n i).val < n from i.isLt),
    dite_eq_left (show (original n j).val < n from j.isLt)]
  rfl

theorem broad_out (h : n ≤ x.val) : broad G x y = if x = y then 1 else 0 := by
  rw [broad, Matrix.of_apply,dite_eq_right (not_lt.mpr h)]

theorem left_in (G : Matrix (Fin n) (Fin n) F)
    (K : Matrix (Fin (span n)) (Fin (span n)) F) (i : Fin n) (y : Fin (span n)) :
    (broad G * K) (original n i) y = ∑ j : Fin n, G i j * K (original n j) y := by
  rw [Matrix.mul_apply]
  symm
  apply Fintype.sum_of_injective (original n) (original n).injective
  · intro z h
    have r : ¬z.val < n := fun g => h ⟨⟨z.val,g⟩,rfl⟩
    rw [broad, Matrix.of_apply,dite_eq_left (show (original n i).val < n from i.isLt),
      dite_eq_right r,zero_mul]
  intro j
  rw [broad_in]

theorem left_out (h : n ≤ x.val) :
    (broad G * K) x y = K x y := by
  rw [Matrix.mul_apply]
  simp [broad_out (G:=G) h]

theorem right_in (G : Matrix (Fin n) (Fin n) F)
    (K : Matrix (Fin (span n)) (Fin (span n)) F) (x : Fin (span n)) (j : Fin n) :
    (K * (broad G)ᵀ) x (original n j) = ∑ i : Fin n, K x (original n i) * G j i := by
  change ((K * (broad G)ᵀ)ᵀ) (original n j) x = _
  rw [Matrix.transpose_mul, Matrix.transpose_transpose, left_in]
  simp only [Matrix.transpose_apply, mul_comm]

theorem right_out (h : n ≤ y.val) :
    (K * (broad G)ᵀ) x y = K x y := by
  change ((K * (broad G)ᵀ)ᵀ) y x = _
  rw [Matrix.transpose_mul, Matrix.transpose_transpose, left_out h,Matrix.transpose_apply]

structure Target (L : Set (Fin n)) (G : Matrix (Fin n) (Fin n) F) (b₀ B R : Mem Bool) : Prop where
  home : ∀ i, R i.val = true ↔ i ∈ L
  move : ∀ i ∈ L, b₀ i.val = B i.val
  inside : ∀ i ∈ L, ∀ j ∉ L, G i j = 0
  outside : ∀ i ∉ L, ∀ j, G i j = if i=j then 1 else 0
  space : Compact.Size B (span n) ≤ 5 * Compact.Size b₀ n

def decode (n k : ℕ) : ℕ × ℕ :=
  if k < n then (0,k)
  else if k < 2*n then (1,k-n)
  else if k < 3*n then (2,k-2*n)
  else if k < 4*n then (3,k-3*n)
  else (4,k-4*n)

theorem decodes (e : k < 5*n) :
    (decode n k).1 < 5 ∧ (decode n k).2 < n ∧ (decode n k).1*n+(decode n k).2 = k := by
  unfold decode
  split_ifs <;> omega

def fan {X : Type} (a : X) (f : ℕ → X) : ℕ → Mem X
  | 0 => fun _ => a
  | k+1 => store (fan a f k) k (f k)

theorem fan_at {X : Type} {a : X} {f : ℕ → X} (h : q < k) :
    fan a f k q = f q := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases e : q=k
    · subst q;simp [fan,store]
    simp [fan,store,e,ih (by omega)]

def rawLeft (n : ℕ) (b₀ R : Mem Bool) (V : Grid F) (q : ℕ) : Grid F :=
  tabRows n b₀ (fun i j => if R i then if q*n+j < span n then V i (q*n+j) else 0 else 0)

def takeLeft (n : ℕ) (B R : Mem Bool) (V : Grid F) (p : Mem (Grid F)) :=
  tabRows (span n) B fun i j =>
    if i < n then if R i then p (decode n j).1 i (decode n j).2 else V i j else V i j

def sendLeft (f₀ : Grid F → Grid F) (n : ℕ) (b₀ B R : Mem Bool) (V : Grid F) :=
  takeLeft n B R V (fan (fun _ _ => 0) (fun q => f₀ (rawLeft n b₀ R V q)) 5)

def first (L : Set (Fin n)) (K : Matrix (Fin (span n)) (Fin (span n)) F) (q : ℕ) :=
  Matrix.of fun i j : Fin n => if i ∈ L then
    if h : q*n+j.val < span n then K (original n i) ⟨_,h⟩ else 0 else 0

def rawRight (n : ℕ) (b₀ : Mem Bool) (A C : Directory) (V : Grid F) (q : ℕ) :=
  tabRows n b₀ (fun i j =>
    if q*count A + whereIs A i < count C then V (row C (q*count A + whereIs A i)) j else 0)

def takeRight (n : ℕ) (B : Mem Bool) (A C : Directory) (V : Grid F) (p : Mem (Grid F)) :=
  tabRows (span n) B fun i j =>
    if j < n then
      p (decode (count A) (whereIs C i)).1 (row A (decode (count A) (whereIs C i)).2) j
    else V i j

def sendRight (f₀ : Grid F → Grid F) (n : ℕ) (b₀ B : Mem Bool) (V : Grid F) :=
  let A := build b₀ n
  let C := build B (span n)
  takeRight n B A C V (fan (fun _ _ => 0) (fun q => f₀ (rawRight n b₀ A C V q)) 5)

def second (K : Matrix (Fin (span n)) (Fin (span n)) F) (A C : Directory) (q : ℕ) :=
  Matrix.of fun i j : Fin n =>
    if h : row C (q*count A + whereIs A i.val) < span n then
      if q*count A + whereIs A i.val < count C then K ⟨_,h⟩ (original n j) else 0
    else 0

variable {f₀ : Grid F → Grid F}
variable (e : Target L G b₀ B R)
include e

theorem left (f : ∀ {K V}, Match.Lined (dark) K V → Match.Lined (dark) (G*K) (f₀ V))
    (v : Match.Lined (lit) K V) :
    Match.Lined (lit) (broad G*K) (sendLeft f₀ n b₀ B R V) := by
  have z (q : ℕ) : Match.Lined (dark) (first L K q) (rawLeft n b₀ R V q) := by
    intro i j h
    change b₀ i.val = true at h
    rw [rawLeft,tabRows_eq _ h j,first,Matrix.of_apply]
    by_cases g : i ∈ L
    · rw [ite_eq_left ((e.home i).mpr g),ite_eq_left g]
      by_cases p : q*n+j.val < span n
      · rw [ite_eq_left p,dite_eq_left p]
        exact v (original n i) ⟨_,p⟩ ((e.move i g).symm.trans h)
      rw [ite_eq_right p,dite_eq_right p]
    rw [ite_eq_right (mt (e.home i).mp g),ite_eq_right g]
  intro x y h
  change B x.val = true at h
  rw [sendLeft,takeLeft,tabRows_eq _ h y]
  by_cases g : x.val < n
  · rw [ite_eq_left g]
    let i := (⟨x.val,g⟩ : Fin n)
    change (if R i.val then _ else _) = (broad G*K) (original n i) y
    rw [left_in]
    by_cases d : i ∈ L
    · rw [ite_eq_left ((e.home i).mpr d)]
      obtain ⟨r,s,t⟩ := decodes (n:=n) (k:=y.val) (by have := y.isLt;unfold span at this;omega)
      let j : Fin n := ⟨_,s⟩
      rw [fan_at r]
      have p := f (z (decode n y.val).1) i j ((e.move i d).trans h)
      refine p.trans ?_
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl ?_
      intro w _
      by_cases l : w ∈ L
      · have h₀ : (decode n y.val).1*n+j.val < span n := t.trans_lt y.isLt
        rw [first, Matrix.of_apply,ite_eq_left l,dite_eq_left h₀]
        exact congrArg (fun a => G i w*K (original n w) a) (Fin.ext t)
      rw [e.inside i d w l,zero_mul,zero_mul]
    rw [ite_eq_right (mt (e.home i).mp d)]
    have w := v (original n i) y h
    simp [e.outside i d]
    exact w
  rw [ite_eq_right g,left_out (le_of_not_gt g)]
  exact v x y h

theorem right (f : ∀ {K V}, Match.Lined (dark) K V → Match.Lined (dark) (K*Gᵀ) (f₀ V))
    (v : Match.Lined (lit) K V) :
    Match.Lined (lit) (K*(broad G)ᵀ) (sendRight f₀ n b₀ B V) := by
  let A := build b₀ n
  let C := build B (span n)
  have ac : Runs A n := built _ _
  have bc : Runs C (span n) := built _ _
  have z (q : ℕ) : Match.Lined (dark) (second K A C q) (rawRight n b₀ A C V q) := by
    intro i j h
    change b₀ i.val = true at h
    rw [rawRight,tabRows_eq _ h j,second,Matrix.of_apply]
    by_cases p : q*count A + whereIs A i.val < count C
    · have l := bc.valid _ p
      rw [ite_eq_left p,dite_eq_left l.1,ite_eq_left p]
      exact v ⟨_,l.1⟩ (original n j) l.2
    rw [ite_eq_right p]
    split <;> simp [p]
  intro x y h
  change B x.val = true at h
  rw [sendRight,takeRight,tabRows_eq _ h y]
  by_cases g : y.val < n
  · rw [ite_eq_left g]
    obtain ⟨t,r⟩ := bc.right x.val x.isLt h
    have s : count C ≤ 5*count A := by rw [ac.size,bc.size];exact e.space
    obtain ⟨q₀,j₀,h₀⟩ := decodes (t.trans_le s)
    let j : Fin n := ⟨_,g⟩
    obtain ⟨i₁,i₂⟩ := ac.valid _ j₀
    let i : Fin n := ⟨_,i₁⟩
    rw [fan_at q₀]
    have p := f (z (decode (count A) (whereIs C x.val)).1) i j i₂
    change _ = (K*(broad G)ᵀ) x (original n j)
    refine p.trans ?_
    rw [Matrix.mul_apply,right_in]
    refine Finset.sum_congr rfl ?_
    intro w _
    rw [Matrix.transpose_apply,second,Matrix.of_apply]
    have h₁ : (decode (count A) (whereIs C x.val)).1*count A + whereIs A i.val = whereIs C x.val := by
      rw [show whereIs A i.val = _ from ac.left _ j₀]
      exact h₀
    have h₂ : row C ((decode (count A) (whereIs C x.val)).1*count A + whereIs A i.val) < span n :=
      (congrArg (row C) h₁).trans_lt (r.trans_lt x.isLt)
    rw [dite_eq_left h₂,ite_eq_left (h₁.trans_lt t)]
    exact congrArg (fun a => K a (original n w) * G j w) (Fin.ext ((congrArg (row C) h₁).trans r))
  rw [ite_eq_right g,right_out (le_of_not_gt g)]
  exact v x y h



omit e

def wide (n N H a b M : ℕ) (κ : Replace.Packet F) (D : Postorder.Split.Table)
    (p₀ : Mem ℕ) (b₀ m B R : Mem Bool) (V : Grid F) : Grid F :=
  sendRight (Road.runLane false n N H a b M κ D p₀ b₀ m) n b₀ B
    (sendLeft (Road.runLane true n N H a b M κ D p₀ b₀ m) n b₀ B R V)

theorem wide_ok [NeZero n] (y : Shell.Permit n N H a b M κ D p₀ b₀)
    (z : Tidy.Order n N H a M Q κ D p₀ b₀ μ m)
    (e : Target L (Road.lengthMap n N H a κ b₀ μ) b₀ B R)
    (v : Match.Lined (lit) K V) :
    Match.Lined (lit) (Repair.transport (broad (Road.lengthMap n N H a κ b₀ μ)) K)
      (wide n N H a b M κ D p₀ b₀ m B R V) := by
  refine right e ?_ (left e ?_ v)
  · exact fun d => Road.applied (side₀:=false) y z d
  · exact fun d => Road.applied (side₀:=true) y z d


variable {X : Type} {z : ι → X}
  {n₀ N₀ H₀ h₀ k₀ M₀ Q₀ : ι → ℕ}
  {q₀ t₀ l₀ m₀ : ι → Mem Bool}
  {A₀ : ι → Replace.Packet F}
  {f : ι → Postorder.Split.Table} {p : ι → Mem ℕ}
  {ν : ∀ i, Fin (n₀ i) → Prop} {a₀ : ι → Grid F}

theorem fan_paid {g : ι → ℕ → Grid F} (b : Budget S)
    (u : ∀ k, Paid F z (fun i => g i k) S) (t : ℕ) :
    Paid F z (fun i => fan (fun _ _ => 0) (g i) t) S := by
  induction t with
  | zero =>
    have h : Fixed F (fun _ : X => fun _ : ℕ => fun _ _ : ℕ => (0:F)) := by circuit
    exact h.paid z b
  | succ t ih =>
    have y := (Fixed.num (F:=F) t).paid z b
    have e : Fixed F (fun x : Mem (Grid F) × ℕ × Grid F => store x.1 x.2.1 x.2.2) := by circuit
    exact (ih.pair (y.pair (u t))).seq (e.paid _ b)

theorem paid_left {j : ι → Grid F → Grid F}
    (ba : Budget S)
    (hp : Paid F z n₀ S) (rq : Paid F z l₀ S)
    (cx : Paid F z t₀ S) (mk : Paid F z q₀ S) (a : Paid F z a₀ S)
    (ex : ∀ i, Match.Room (n₀ i) (Compact.Size (l₀ i) (n₀ i)) (S i))
    (ey : ∀ i, Match.Room (span (n₀ i)) (Compact.Size (t₀ i) (span (n₀ i))) (S i))
    (cost : ∀ U, Paid F z U S → Paid F z (fun i => j i (U i)) S) :
    Paid F z (fun i => sendLeft (j i) (n₀ i) (l₀ i) (t₀ i) (q₀ i) (a₀ i)) S := by
  have x : Fixed F (fun x : (((ℕ × ℕ × Mem Bool × Grid F) × ℕ) × ℕ) =>
      if x.1.1.2.2.1 x.1.2 then
        if x.1.1.2.1*x.1.1.1+x.2 < span x.1.1.1 then
          x.1.1.2.2.2 x.1.2 (x.1.1.2.1*x.1.1.1+x.2) else 0
      else 0) := by circuit
  have y := (show Fixed F (fun n : ℕ => span n) from by circuit)
  have zz : Paid F z (fun i => fan (fun _ _ => 0)
      (fun q => j i (rawLeft (n₀ i) (l₀ i) (q₀ i) (a₀ i) q)) 5) S := by
    refine fan_paid ba (fun q => cost _ ?_) 5
    have qp := (Fixed.num (F:=F) q).paid z ba
    exact (hp.pair (rq.pair (hp.pair (qp.pair (mk.pair a))))).seq (paid_rows x _ ba ex)
  have u : Fixed F (fun x : (((ℕ × Mem Bool × Grid F × Mem (Grid F)) × ℕ) × ℕ) =>
      if x.1.2 < x.1.1.1 then if x.1.1.2.1 x.1.2 then
        x.1.1.2.2.2 (decode x.1.1.1 x.2).1 x.1.2 (decode x.1.1.1 x.2).2
      else x.1.1.2.2.1 x.1.2 x.2 else x.1.1.2.2.1 x.1.2 x.2) := by circuit
  exact ((hp.seq (y.paid _ ba)).pair (cx.pair (hp.pair (mk.pair (a.pair zz))))).seq
    (paid_rows u _ ba ey)

theorem paid_right {j : ι → Grid F → Grid F}
    (ba : Budget S)
    (hp : Paid F z n₀ S) (rq : Paid F z l₀ S)
    (cx : Paid F z t₀ S) (a : Paid F z a₀ S)
    (ex : ∀ i, Match.Room (n₀ i) (Compact.Size (l₀ i) (n₀ i)) (S i))
    (ey : ∀ i, Match.Room (span (n₀ i)) (Compact.Size (t₀ i) (span (n₀ i))) (S i))
    (cost : ∀ U, Paid F z U S → Paid F z (fun i => j i (U i)) S) :
    Paid F z (fun i => sendRight (j i) (n₀ i) (l₀ i) (t₀ i) (a₀ i)) S := by
  have y := hp.seq ((show Fixed F (fun n : ℕ => span n) from by circuit).paid _ ba)
  have t := (rq.pair hp).seq (Compact.pay_build _ ba (fun i => (ex i).1))
  have w := (cx.pair y).seq (Compact.pay_build _ ba (fun i => (ey i).1))
  have x : Fixed F (fun x : (((ℕ × Directory × Directory × Grid F) × ℕ) × ℕ) =>
      if x.1.1.1*count x.1.1.2.1 + whereIs x.1.1.2.1 x.1.2 < count x.1.1.2.2.1 then
        x.1.1.2.2.2 (row x.1.1.2.2.1 (x.1.1.1*count x.1.1.2.1 + whereIs x.1.1.2.1 x.1.2)) x.2
      else 0) := by circuit
  have zz : Paid F z (fun i => fan (fun _ _ => 0)
      (fun q => j i (rawRight (n₀ i) (l₀ i) (build (l₀ i) (n₀ i))
        (build (t₀ i) (span (n₀ i))) (a₀ i) q)) 5) S := by
    refine fan_paid ba (fun q => cost _ ?_) 5
    have qp := (Fixed.num (F:=F) q).paid z ba
    exact (hp.pair (rq.pair (qp.pair (t.pair (w.pair a))))).seq (paid_rows x _ ba ex)
  have u : Fixed F (fun x : (((ℕ × Directory × Directory × Grid F × Mem (Grid F)) × ℕ) × ℕ) =>
      if x.2 < x.1.1.1 then
        x.1.1.2.2.2.2 (decode (count x.1.1.2.1) (whereIs x.1.1.2.2.1 x.1.2)).1
          (row x.1.1.2.1 (decode (count x.1.1.2.1) (whereIs x.1.1.2.2.1 x.1.2)).2) x.2
      else x.1.1.2.2.2.1 x.1.2 x.2) := by circuit
  exact (y.pair (cx.pair (hp.pair (t.pair (w.pair (a.pair zz)))))).seq (paid_rows u _ ba ey)

theorem paid_wide (δ₀ : 0 < δ)
    (v : ∀ i, Shell.Qualified (n₀ i) (N₀ i) (H₀ i) (k₀ i) (h₀ i) (M₀ i) (A₀ i) (f i) (p i) (l₀ i))
    (u : ∀ i, Tidy.Order (n₀ i) (N₀ i) (H₀ i) (k₀ i) (M₀ i) (Q₀ i) (A₀ i)
      (f i) (p i) (l₀ i) (ν i) (m₀ i))
    (V : ι → Grid F) (B R : ι → Mem Bool) (ba : Budget S)
    (s₁ : ∀ i, Slice.price δ (N₀ i) (H₀ i) (M₀ i) ≤ S i)
    (s₂ : ∀ i, Tidy.bill δ (N₀ i) (H₀ i) (M₀ i) (Q₀ i) ≤ S i)
    (ex : ∀ i, Match.Room (n₀ i) (Compact.Size (l₀ i) (n₀ i)) (S i))
    (ey : ∀ i, Match.Room (span (n₀ i)) (Compact.Size (B i) (span (n₀ i))) (S i)) :
    Paid F (fun i => ((onlyTicket (n₀ i) (N₀ i) (H₀ i) (h₀ i) (M₀ i) (A₀ i) (f i) (p i) (l₀ i)
      (V i),k₀ i,m₀ i),B i,R i)) (fun i => wide (n₀ i) (N₀ i) (H₀ i) (k₀ i) (h₀ i) (M₀ i) (A₀ i)
        (f i) (p i) (l₀ i) (m₀ i) (B i) (R i) (V i)) S := by
  let Z := fun i => ((onlyTicket (n₀ i) (N₀ i) (H₀ i) (h₀ i) (M₀ i) (A₀ i) (f i) (p i) (l₀ i)
      (V i),k₀ i,m₀ i),B i,R i)
  have x : Paid F Z Z S := Paid.input
  have cost (s : Bool) (u₀ : ι → Grid F) (t : Paid F Z u₀ S) :
      Paid F Z (fun i => Road.runLane s (n₀ i) (N₀ i) (H₀ i) (k₀ i) (h₀ i) (M₀ i) (A₀ i)
        (f i) (p i) (l₀ i) (m₀ i) (u₀ i)) S :=
    ((x.fst.fst.fst.pair t).pair x.fst.snd).seq (Road.paid_lane s δ₀ v u u₀ ba s₁ s₂)
  have r := x.fst.fst.fst
  have c := paid_left ba r.fst.fst r.snd.fst x.snd.fst x.snd.snd x.fst.fst.snd ex ey (cost true)
  exact paid_right ba r.fst.fst r.snd.fst x.snd.fst c ex ey (cost false)

end NR15.Root.Court
