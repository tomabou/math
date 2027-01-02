import NR15.Root.ConcatTape

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Partition
open NR53 NR15.Run Finset NR15.Root.Flag NR15.Root.Flag.M1
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur

variable {F I : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
    {K : Matrix I I F} {h : I → I} {e : I → ℕ} {χ : I → Bool} {p : I → ℤ}
    {S T U V B : Finset I} {v : Seed F} {f : I → F} {l t u : Stack} {L M : List (Section I F)}
    {i j k : I} {m n : ℕ} {A C : Inventory F} {q : Mem Bool} {D : Mem F}

variable (s : Stored K h e χ v)
    (l₀ : Stack.Lists l (S.image e)) (t₀ : Stack.Lists t ((dark χ univ).image e))
    (q₀ : pending e T q) (g : Graded K χ Bool.not) (pr : Graded K p Neg.neg)

def job {X Y : Type} {P : Row X Y} (b : Bill F P) : Job F X Y where
  Runs x y n := ∃ r, P x y r ∧ r ≤ n ∧ 0 < n
  pos := fun ⟨_,_,_,u⟩ => u
  mono := fun ⟨r,p,z,w⟩ d => ⟨r,p,z.trans (Nat.cast_le.mpr d),w.trans_le d⟩
  pay := b.weaken 1 fun ⟨n,⟨r,p,z,_⟩,v⟩ => ⟨r,p,by simpa using z.trans v⟩

abbrev OArg (F : Type) := (Seed F × Stack) × ℕ
def rowOn (v : Seed F) (l : Stack) (i : ℕ) :=
  Stack.spread l (fun _ => 0) (fun j => matrix v j i)

def m1 (v : Seed F) (l : Stack) (i : ℕ) :=
  M1.process (slide v l,rowOn v l i)

theorem quick_rowOn : Quick F (fun x : OArg F => x.1.2.1)
    (fun x => rowOn x.1.1 x.1.2 x.2) :=
  Stack.pay_spread (show Fixed F (fun x : OArg F × ℕ =>
    matrix x.1.1.1 x.2 x.1.2) by circuit)
    (by circuit) (by circuit) (Quick.unit _) (fun _ => by simp)

def m1op (F : Type) [Field F] [DecidableEq F] : Job F (OArg F) (M1.Report F) :=
  ((Job.fast _ _ quick_rowOn).along id (by circuit)).seq <|
    (Job.step (fun x => (slide x.1.1.1 x.1.1.2,x.2)) (by circuit)).seq (job pay_process)

theorem dark_cast (χ : I → Bool) (S : Finset I) :
    (dark (here S χ) univ).card = (dark χ S).card := by
  have x : castOut (dark (here S χ) univ) = dark χ S := by
    ext k
    constructor
    · intro m
      obtain ⟨i,v,rfl⟩ := mem_image.mp m
      exact mem_filter.mpr ⟨i.property,(mem_filter.mp v).2⟩
    intro m
    obtain ⟨d,e⟩ := mem_filter.mp m
    exact mem_image.mpr ⟨⟨k,d⟩,mem_filter.mpr ⟨mem_univ _,e⟩,rfl⟩
  rw [← x,castOut,card_image_of_injective _ Subtype.val_injective]

theorem dark_le (χ : I → Bool) (a : S ⊆ T) : dark χ S ⊆ dark χ T :=
  fun _ m => mem_filter.mpr ⟨a (mem_filter.mp m).1,(mem_filter.mp m).2⟩

include s l₀ g pr
theorem m1_result (a : Stars K h) (b : AllOrNone h S) (i : I) :
    let y := m1 v l (e i)
    (m1op F).Runs ((v,l),e i) y (2*(S.card+1)*((dark χ S).card+1)) ∧
      ∃ L U, Reached K h S (K i) S L U ∧ Print e L y.1 ∧ Stack.Lists y.2 (U.image e) ∧
        Toned χ p L := by
  have t (j : S) : rowOn v l (e i) (here S e j) = cut S (K i) j := by
    have m : e j ∈ support l := l₀.1.symm ▸ mem_image_of_mem _ j.property
    rw [rowOn,show here S e j = e j from rfl,Stack.spread_on m,s.input]
    rfl
  have c := slid s a b l₀
  have k : Graded (within S K) (here S χ) Bool.not := g.sub _
  have z : ∃ w, Hubs.MonoRow (here S χ) w (cut S (K i)) :=
    ⟨!(χ i),fun j => g _ _⟩
  have d := process_cost c (a.restrict b) k z t
  have j := selected c (a.restrict b) k z t (pr.sub _) ⟨-(p i),fun j => pr _ _⟩
  rw [N,R,dark_cast,Fintype.card_coe] at d
  have w := l₀.2.trans (card_image_of_injective _ s.inj)
  have r : l.1 + 1 ≤ 2*(S.card+1)*((dark χ S).card+1) := by rw [w]; nlinarith
  exact ⟨⟨(((v,l),e i),rowOn v l (e i)),⟨rfl,rfl,r⟩,
    (slide v l,rowOn v l (e i)),⟨rfl,by omega⟩,⟨_,d,le_rfl,by omega⟩⟩,j.lift (s:=a) (p:=p)⟩

end NR15.Root.Partition
