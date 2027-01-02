import NR53.OrderPanelProof

/-! One insertion code performs all four index transfers and both inverse table updates under one computed plan. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.OrderTree
open Finset
variable {S T U V : Finset ℕ} {a b c f g h i j k m n r s t u v w x y z H : ℕ}
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {X : Type}
open PriorityTree
variable {B : Board} {A : Mem ℕ} {T₀ : I → ℝ}
  {e₀ : I → X} {h₀ i₀ a₀ j₀ r₀ : X → ℕ} {B₀ : X → Board}
open Phys.Uncut.Timeline.Track (pointAt point_mem point_present point_strict point_image)
variable {P : Plan} {p₀ : X → Plan}
variable {M C : Board} {v₀ : X → Bool} {bit : Bool}
variable {f₁ : X → Mem ℕ} {p₁ : I → Plan} {M₁ : I → Board} {b₁ : I → Bool}
  {u₁ j₁ : I → ℕ} {Q₁ R₁ : I → Mem ℕ}
variable {D E W : Finset ℕ}

abbrev Request := (ℕ × Panel) × ℕ × ℕ × Bits
def chosen (r : Request) := plan r.1.2.1.1 r.1.1 r.2.1
def requestCost (r : Request) := effort r.1.1 r.1.2 r.2.1
def answer (r : Request) := insertAt r.1.1 r.1.2 r.2.1 r.2.2.1 r.2.2.2

theorem fixed_start : Fixed F (fun _ : X => start) := by
  have t := fixed_clear (F:=F) (X:=X)
  have v := (Fixed.num 0 (X:=X) (F:=F)).empty
  exact (t.pair (v.pair v)).pair (t.pair (t.pair t))

theorem paid_enlarge (F : Type) [Field F] [DecidableEq F] :
    Paid F (fun r : Request => (r,chosen r)) answer (fun r => (bill (chosen r):ℝ)) := by
  let x := fun r : Request => (r,chosen r)
  have v := Fixed.var (F:=F) (X:=Request × Plan)
  have o := v.fst.fst.snd
  have p := v.snd
  have a := v.fst.snd.snd.fst
  have b := v.fst.snd.snd.snd
  have f := o.fst
  have w := paid_transport p f.fst (.bit true) x
  have g := paid_forward p f.snd.snd a f.snd.fst x
  have t := paid_inverse p f.snd.snd a x
  exact (w.pair (g.pair t)).pair ((paid_transport p o.snd.fst b.fst x).pair
    ((paid_transport p o.snd.snd.fst b.snd.fst x).pair
      (paid_transport p o.snd.snd.snd b.snd.snd x)))

theorem insert_program (F : Type) [Field F] [DecidableEq F] :
    Paid F id answer (fun r => (requestCost r:ℝ)) := by
  have v := Fixed.var (F:=F) (X:=Request)
  have p : Paid F id chosen (fun r => (requestCost r:ℝ)) :=
    paid_plan v.fst.snd.fst.fst v.snd.fst v.fst.fst
      (volume_budget (fun r : Request => r.1.1) chosen) (fun _ => volume_ge ..)
  exact (Paid.input.pair p).seq ((paid_enlarge F).mono (fun _ => volume_bill ..))

/-! The cost of adjusting the three indicators includes the construction of the address bound and the depth of every updated path. -/
section
variable {C₀ : File} {G : Panel} {L R K : Finset ℕ}

def access (H : ℕ) := H+2
theorem access_budget (r : I → ℕ) :
    Budget (fun i => (access (r i):ℝ)) := by
  intro i
  simp only [access,Nat.cast_add,Nat.cast_ofNat]
  linarith [Nat.cast_nonneg (α:=ℝ) (r i)]

theorem access_ge (h : ℕ) : (h:ℝ) ≤ access h := Nat.cast_le.mpr (Nat.le_add_right ..)

theorem paid_set_board (r : Fixed F h₀) (b : Fixed F B₀)
    (i : Fixed F i₀) (v : Fixed F v₀) (x : I → X) :
    Paid F x (fun j => update (2^h₀ (x j)) (B₀ (x j)) (i₀ (x j)) (if v₀ (x j) then 1 else 0))
      (fun j => (access (h₀ (x j)):ℝ)) := by
  have u := Fixed.var (F:=F) (X:=X × ℕ)
  have h := access_budget (fun i => h₀ (x i))
  have p := paid_power r h (fun _ => access_ge _)
  have y := (u.fst.seq v).branch (.num 1) (.num 0)
  exact (Paid.input.pair p).seq (paid_update u.snd (u.fst.seq b) (u.fst.seq i) y _ h
    (fun j => Nat.cast_le.mpr (log_slots (h₀ (x j)))))

/-! One independent channel returns the count strictly before a cut and, if present, the first handle at or to the right of the cut. -/
abbrev Result := ℕ × ℕ × Bool × ℕ
def query (H : ℕ) (c : File) (a : ℕ) (M : Board) : Result :=
  let i := prefixAt M H a
  let n := population H M
  (i,n,if i < n then (true,handleAt H c M i) else (false,0))

structure Reply (C₀ : File) (E : Finset ℕ) (a : ℕ) (z : Result) : Prop where
  prior : z.1 = priorTo E C₀ a
  count : z.2.1 = #E
  found : z.2.2.1 = true → z.2.2.2 ∈ E ∧ a ≤ C₀.2.1 z.2.2.2 ∧
    ∀ j ∈ E, a ≤ C₀.2.1 j → C₀.2.1 z.2.2.2 ≤ C₀.2.1 j
  missed : z.2.2.1 = false → ∀ j ∈ E, C₀.2.1 j < a

theorem Stored.query (s₀ : Stored H D S C₀) (q : E ⊆ D) (m : Keeps H C₀ E M)
    (l : a < 2^H) : Reply C₀ E a (OrderTree.query H C₀ a M) := by
  simp only [OrderTree.query,s₀.before q m l,s₀.total q m]
  split
  next e =>
    obtain ⟨t,z⟩ := s₀.select q m e
    rw [← s₀.before_eq q] at z
    have r := (s₀.before_eq q a).symm
    refine ⟨rfl,rfl,fun _ => ⟨t,?_,?_⟩,by intro h;contradiction⟩
    · exact le_of_not_gt fun y => (before_strict (mem_image_of_mem _ t) y).ne (z.trans r)
    intro j u w
    exact le_of_not_gt fun b => (before_strict (mem_image_of_mem _ u) b).not_ge
      ((z.trans r).le.trans (before_mono _ w))
  next e =>
    refine ⟨rfl,rfl,by intro h;contradiction,fun _ j u => ?_⟩
    by_contra! w
    have g := (s₀.handle q m u).1
    rw [← s₀.before_eq q] at g e
    exact e (lt_of_le_of_lt (before_mono _ w) g)

/-! Flip any combination of status bits in place, including erasing a handle from all three live subsets. -/
def toggle (E : Finset ℕ) (i : ℕ) (b : Bool) :=
  if b then insert i E else E.erase i
def setAt (H : ℕ) (c : File) (B : Board) (i : ℕ) (b : Bool) :=
  update (2^H) B (c.2.1 i) (if b then 1 else 0)
def adjust (H : ℕ) (G : Panel) (i : ℕ) (b : Bits) : Panel :=
  (G.1,setAt H G.1 G.2.1 i b.1,setAt H G.1 G.2.2.1 i b.2.1,setAt H G.1 G.2.2.2 i b.2.2)

theorem toggle_sub (t : E ⊆ D) (r : i ∈ D) (b : Bool) : toggle E i b ⊆ D := by
  cases b
  · exact (erase_subset _ _).trans t
  exact insert_subset r t

theorem Stored.set (s₀ : Stored H D S C₀) (q : E ⊆ D) (m : Keeps H C₀ E M)
    (r : i ∈ D) (b : Bool) : Keeps H C₀ (toggle E i b) (setAt H C₀ M i b) := by
  have y : Registers H (E.image C₀.2.1) M := m
  unfold Keeps toggle setAt
  split
  · rw [image_insert];exact y.enable (s₀.small r)
  have p : (E.erase i).image C₀.2.1 = (E.image C₀.2.1).erase (C₀.2.1 i) := by
    ext j
    simp only [mem_erase,mem_image]
    constructor
    · rintro ⟨x,⟨n,l⟩,rfl⟩
      exact ⟨fun t => n (s₀.links.qinj (q l) r t),x,l,rfl⟩
    rintro ⟨n,x,l,rfl⟩
    exact ⟨x,⟨fun t => n (congrArg _ t),l⟩,rfl⟩
  rw [p];exact y.disable (s₀.small r)

theorem Holds.adjust (q : Holds H D S L R K G) (t : i ∈ D) (b : Bits) :
    Holds H D S (toggle L i b.1) (toggle R i b.2.1) (toggle K i b.2.2)
      (OrderTree.adjust H G i b) :=
  ⟨q.file,toggle_sub q.left t _,toggle_sub q.right t _,toggle_sub q.keys t _,
    q.file.set q.left q.leftIndex t _,q.file.set q.right q.rightIndex t _,
    q.file.set q.keys q.keyIndex t _⟩

/-! The same prefix and selection code works for each of the three independent indicator tables. -/
theorem paid_adjust {g : X → Panel} {b : X → Bits} (r : Fixed F h₀) (s : Fixed F g)
    (i : Fixed F i₀) (v : Fixed F b) (x : I → X) :
    Paid F x (fun j => adjust (h₀ (x j)) (g (x j)) (i₀ (x j)) (b (x j)))
      (fun j => (access (h₀ (x j)):ℝ)) := by
  have a := s.fst.snd.fst.get i
  exact (s.fst.paid x (access_budget _)).pair
    ((paid_set_board r s.snd.fst a v.fst x).pair
      ((paid_set_board r s.snd.snd.fst a v.snd.fst x).pair
        (paid_set_board r s.snd.snd.snd a v.snd.snd x)))

theorem paid_query {c : X → File} (r : Fixed F h₀) (t : Fixed F c)
    (a : Fixed F a₀) (b : Fixed F B₀) (x : I → X) :
    Paid F x (fun j => query (h₀ (x j)) (c (x j)) (a₀ (x j)) (B₀ (x j)))
      (fun j => (access (h₀ (x j)):ℝ)) := by
  let y := fun j => (x j,prefixAt (B₀ (x j)) (h₀ (x j)) (a₀ (x j)))
  have h := access_budget (fun j => h₀ (x j))
  have p := paid_prefix b a r h (fun _ => access_ge _)
  have w := Fixed.var (F:=F) (X:=X × ℕ)
  have q : Paid F y (fun j => selectAt (B₀ (x j)) (h₀ (x j)) 0 (y j).2)
      (fun j => (access (h₀ (x j)):ℝ)) :=
    paid_select (w.fst.seq b) (w.fst.seq r) (.num 0) w.snd h (fun _ => access_ge _)
  have u := Fixed.var (F:=F) (X:=(X × ℕ) × ℕ)
  have v := u.fst.fst
  have z := (((v.seq b).get (v.seq r)).get (.num 0)).snd.snd.fst
  have l := u.fst.snd
  have f := (v.seq t).snd.snd.get u.snd
  exact (Paid.input.pair p).seq ((Paid.input.pair q).thenFixed (l.pair (z.pair
    (Fixed.by_test (l.lt z) ((Fixed.bit true).pair f) ((Fixed.bit false).pair (.num 0))))) h)

/-! A common cut returns the number, prefix cardinality and first possible continuation in each set. -/
abbrev Triple := Result × Result × Result
def inspect (H : ℕ) (G : Panel) (a : ℕ) : Triple :=
  (query H G.1 a G.2.1,query H G.1 a G.2.2.1,query H G.1 a G.2.2.2)
def Answers (G : Panel) (L R K : Finset ℕ) (a : ℕ) (z : Triple) :=
  Reply G.1 L a z.1 ∧ Reply G.1 R a z.2.1 ∧ Reply G.1 K a z.2.2
theorem Holds.inspect (p : Holds H D S L R K G) (q : a < 2^H) :
    Answers G L R K a (OrderTree.inspect H G a) :=
  ⟨p.file.query p.left p.leftIndex q,p.file.query p.right p.rightIndex q,
    p.file.query p.keys p.keyIndex q⟩

theorem paid_inspect {g : X → Panel} (r : Fixed F h₀) (s : Fixed F g)
    (a : Fixed F a₀) (x : I → X) :
    Paid F x (fun j => inspect (h₀ (x j)) (g (x j)) (a₀ (x j)))
      (fun j => (access (h₀ (x j)):ℝ)) :=
  (paid_query r s.fst a s.snd.fst x).pair ((paid_query r s.fst a s.snd.snd.fst x).pair
    (paid_query r s.fst a s.snd.snd.snd x))

end

end NR53.OrderTree
