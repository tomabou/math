import GMP.Time.Search.ScreenResults

/-!
# Converting the selected minima into scalar calendar keys
-/

namespace GMP.Search.Screen

open GMP.Cost GMP.Queries.Digit

variable {X U : Type} {J : Judge X U} {x : X} {i j b k n h r d c m : ℕ}
  {a : Array U} {s s' : Sparse} {v v' q t : Array ℕ} {f : U → Record}
  {u : U} {l l' : List U}

structure Formatter (X K : Type) where
  build : X × ℕ → Run K
  blank : K
  checked : Expr Bit build
  scalar : Scalar Bit K
  price : ∀ z, (build z).2 ≤ 15

variable {K : Type} {F : Formatter X K} {A : Array K}

def showKey (F : Formatter X K) (x : X) (i : ℕ) := (F.build (x,i)).1

def append (F : Formatter X K) (z : ℕ × X × Array K) : Run (X × Array K) :=
  Cost.bind (F.build (z.2.1,z.1)) fun y =>
  Cost.frame Cost.appendCell (z.2.1,z.2.2,y)

theorem append_checked (F : Formatter X K) : Checked Bit (append F) := by
  certify_cost [F.checked,Pouch.appendA F.scalar]

def gather (F : Formatter X K) := Each.run (append F) 0

theorem gather_checked (F : Formatter X K) : Checked Bit (gather F) :=
  Each.checked .index (append_checked F) _

theorem appended (F : Formatter X K) (x : X) (A : Array K) (v : List ℕ) :
    ∃ c, Each.applyAll (append F) v (x,A) = ((x,A ++ (v.map (showKey F x)).toArray),c) ∧
      c ≤ 21*v.length := by
  induction v generalizing A with
  | nil => exact ⟨0,by simp [Each.applyAll,ret],le_rfl⟩
  | cons i l ih =>
    obtain ⟨c,e,h⟩ := ih (A.push (showKey F x i))
    have r : A.push (showKey F x i) ++ (l.map (showKey F x)).toArray =
        A ++ ((i::l).map (showKey F x)).toArray := by apply Array.ext'; simp
    refine ⟨(F.build (x,i)).2+4+1+c+1,?_,?_⟩
    · rw [Each.applyAll]
      simp only [append,Cost.bind,Cost.frame,Cost.appendCell,← show showKey F x i = (F.build (x,i)).1 from rfl,e,r]
    have := F.price (x,i)
    rw [List.length_cons,Nat.mul_succ]
    omega

def format (F : Formatter X K) (z : X × Array ℕ) : Run (X × Array K) :=
  Cost.bind (Cost.extend z 0 F.blank) fun y =>
  Cost.bind (gather F (y.1.2,y.1.1,y.2)) fun t =>
  ret t.2

theorem format_checked (F : Formatter X K) : Checked Bit (format F) := by
  exact .pipe (.extend F.scalar (.lit .index 0) (.lit F.scalar F.blank))
    (.pipe (.input (.comp (.split .swap .arg) .assoc) (gather_checked F)) (.value .snd))

theorem format_spec (F : Formatter X K) (x : X) (v : Array ℕ) :
    ∃ c, format F (x,v) = ((x,(v.toList.map (showKey F x)).toArray),c) ∧
      c ≤ 7+24*v.size := by
  obtain ⟨c,e,t⟩ := appended F x #[] v.toList
  rw [Array.length_toList] at t
  refine ⟨1+(c+4+3*v.size+0+1)+1,?_,by omega⟩
  simp only [format,Cost.bind,Cost.extend,Cost.alloc,Array.replicate_zero,gather,
    Each.run_eq,e,Array.empty_append,ret]

end GMP.Search.Screen

/-!
# Composable scalar preprocessing of one high turn or one Grow scan
-/

namespace GMP.Search.Screen

open GMP.Cost GMP.Queries.Digit

variable {X U : Type} {J : Judge X U} {x : X} {i j b k n h r d c m : ℕ}
  {a : Array U} {s s' : Sparse} {v v' q t : Array ℕ} {f : U → Record}
  {u : U} {l l' : List U}

variable {K : Type} {F : Formatter X K} {A : Array K}

def process (J : Judge X U) (F : Formatter X K) (z : ℕ × X × Array U) :=
  Cost.bind (run J z) (format F)

theorem process_checked (J : Judge X U) (F : Formatter X K) : Checked Bit (process J F) :=
  .pipe (run_checked J) (format_checked F)

structure Result (f : U → Record) (l : List U) (n : ℕ) (key : ℕ → K)
    (A : Array K) : Prop where
  raw : ∃ q, Holds f l n q ∧ A.toList = q.toList.map key

theorem process_spec (F : Formatter X K) (k : ∀ u ∈ a, Legal (J.see x) n u) :
    ∃ A c, process J F (n,x,a) = ((x,A),c) ∧
      Result (J.see x) a.toList n (showKey F x) A ∧
      c ≤ 60+490*a.size+A.size*rate n := by
  obtain ⟨q,i,e,r,h⟩ := run_spec k
  obtain ⟨j,t,m⟩ := format_spec F x q
  refine ⟨_,i+j+1,?_,⟨⟨q,r,List.toList_toArray⟩⟩,?_⟩
  · simp only [process,Cost.bind,e,t]
  have h₁ := r.small
  rw [Array.length_toList] at h₁
  simp only [List.size_toArray,List.length_map,Array.length_toList]
  omega

variable {key : ℕ → K}

theorem Result.sound (z : Result f l n key A) {y : K} (m : y ∈ A) :
    ∃ b i, Rel f l b i ∧ key i = y := by
  obtain ⟨q,t,e⟩ := z.raw
  have h : y ∈ q.toList.map key := e ▸ (by simpa using m : y ∈ A.toList)
  obtain ⟨i,mem,rfl⟩ := List.mem_map.mp h
  obtain ⟨b,w⟩ := t.record i (by simpa using mem)
  exact ⟨b,i,w,rfl⟩

theorem Result.minimum (z : Result f l n key A) (r : Rel f l b i) :
    ∃ j, key j ∈ A ∧ j ≤ i ∧ Rel f l b j := by
  obtain ⟨q,t,e⟩ := z.raw
  obtain ⟨j,h,w⟩ := t.minimum r
  refine ⟨j,?_,w⟩
  have k : key j ∈ A.toList := by rw [e]; exact List.mem_map.mpr ⟨_,by simpa using h,rfl⟩
  simpa using k

theorem Result.count (z : Result f l n key A) (h : K → ℕ)
    (a : ∀ ⦃b i⦄, Rel f l b i → h (key i) = b) :
    (A.toList.map h).toFinset.card = A.size := by
  obtain ⟨q,t,e⟩ := z.raw
  have k := congrArg List.length e
  simp only [Array.length_toList,List.length_map] at k
  rw [e,k,List.map_map]
  exact t.count (h ∘ key) a

theorem Result.sorted [LinearOrder K] (z : Result f l n key A)
    (h : Monotone key) : A.toList.Pairwise (· ≤ ·) := by
  obtain ⟨q,t,e⟩ := z.raw
  rw [e,List.pairwise_map]
  exact t.sorted.imp fun r => h r

end GMP.Search.Screen

