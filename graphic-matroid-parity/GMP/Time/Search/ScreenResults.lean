import GMP.Time.Search.QueueSort
import GMP.Time.Search.Each
import GMP.Time.Sparse
import GMP.Time.Search.PouchSort

/-!
# A scalar filter retaining the first candidate per current block
-/

namespace GMP.Search.Screen

open GMP.Cost GMP.Queries.Digit

abbrev Record := Bool × ℕ × ℕ
abbrev ListData := Sparse × Array ℕ
abbrev Stage (X : Type) := X × ListData

structure Judge (X U : Type) where
  probe : X × U → Run Record
  default : U
  checked : Expr Bit probe
  scalar : Scalar Bit U
  price : ∀ z, (probe z).2 ≤ 350

variable {X U : Type} {J : Judge X U} {x : X} {i j b k n h r d c m : ℕ}
  {a : Array U} {s s' : Sparse} {v v' q t : Array ℕ} {f : U → Record}
  {u : U} {l l' : List U}

def Judge.see (J : Judge X U) (x : X) (u : U) := (J.probe (x,u)).1

def Rel (f : U → Record) (l : List U) (b i : ℕ) :=
  ∃ u ∈ l, f u = (true,b,i)

def accepted (f : U → Record) (l : List U) (b : ℕ) := ∃ i, Rel f l b i
def Legal (f : U → Record) (n : ℕ) (u : U) := (f u).1 = true → (f u).2.1 < n

structure Packed (f : U → Record) (l : List U) (n : ℕ) (s : Sparse) (v : Array ℕ) : Prop where
  size : s.size = n
  short : v.size ≤ l.length
  unique : v.toList.Nodup
  range : ∀ b ∈ v, b < n
  exact : ∀ b, b ∈ v ↔ s.value b ≠ 0
  owner : ∀ b ∈ v, Rel f l b (s.value b - 1)
  covers : ∀ ⦃b i⦄, Rel f l b i → b ∈ v ∧ s.value b ≤ i+1

theorem Rel.snoc :
    Rel f (l++[u]) b i ↔ Rel f l b i ∨ f u = (true,b,i) := by
  simp [Rel,or_and_right,exists_or]

theorem Packed.empty (f : U → Record) (n : ℕ) :
    Packed f [] n (Sparse.reserve n).1 #[] := by
  constructor <;> simp [Rel]

theorem Packed.members (w : Packed f l n s v) : b ∈ v ↔ accepted f l b :=
  ⟨fun m => ⟨_,w.owner _ m⟩,fun ⟨_,m⟩ => (w.covers m).1⟩

end GMP.Search.Screen

/-!
# Minimum keys and distinct occupied classes after each insertion
-/

namespace GMP.Search.Screen

open GMP.Cost GMP.Queries.Digit

variable {X U : Type} {J : Judge X U} {x : X} {i j b k n h r d c m : ℕ}
  {a : Array U} {s s' : Sparse} {v v' q t : Array ℕ} {f : U → Record}
  {u : U} {l l' : List U}

theorem Packed.skip (w : Packed f l n s v)
    (h : ∀ b i, f u = (true,b,i) → s.value b ≠ 0 ∧ s.value b ≤ i+1) :
    Packed f (l++[u]) n s v := by
  refine ⟨w.size,w.short.trans (by simp),w.unique,w.range,w.exact,?_,?_⟩
  · exact fun _ m => Rel.snoc.mpr (.inl (w.owner _ m))
  intro b i m
  rcases Rel.snoc.mp m with r|r
  · exact w.covers r
  exact ⟨(w.exact _).mpr (h b i r).1,(h b i r).2⟩

def insert (s : Sparse) (v : Array ℕ) (b : ℕ) :=
  if s.value b = 0 then v.push b else v

theorem Packed.present (w : Packed f l n s v) (b j : ℕ) :
    j ∈ insert s v b ↔ j = b ∨ j ∈ v := by
  by_cases e : s.value b = 0
  · simp [insert,e,or_comm]
  rw [insert,ite_eq_right e]
  exact ⟨Or.inr,fun k => k.elim (fun h => h.symm ▸ (w.exact b).mpr e) id⟩

theorem Packed.list (w : Packed f l n s v) (b : ℕ) :
    (insert s v b).toList.Nodup ∧ (insert s v b).size ≤ v.size+1 := by
  unfold insert
  split
  · next h =>
    simp only [Array.toList_push,List.nodup_append,Array.size_push,le_refl,and_true]
    refine ⟨w.unique,by simp,?_⟩
    intro i m j g eq
    have e0 : i = b := eq.trans (List.mem_singleton.mp g)
    have u : b ∈ v := e0 ▸ (by simpa using m : i ∈ v)
    exact (w.exact _).mp u h
  exact ⟨w.unique,Nat.le_succ _⟩

theorem Packed.change (w : Packed f l n s v) (a : f u = (true,b,i))
    (r : b < n) (m : s.value b = 0 ∨ i+1 < s.value b) :
    Packed f (l++[u]) n (Sparse.setAt (s,b,i+1)).1 (insert s v b) := by
  have e := Sparse.value_setAt (show b < s.size by rwa [w.size]) (i+1)
  obtain ⟨t,g⟩ := w.list b
  refine ⟨(Sparse.size_setAt ..).trans w.size,g.trans ?_,t,?_,?_,?_,?_⟩
  · simpa using w.short
  · intro j p
    rcases (w.present b j).mp p with rfl|p
    · exact r
    exact w.range _ p
  · intro j
    rw [w.present,e]
    by_cases f : b = j
    · simp [f]
    simp [f,Ne.symm f,w.exact]
  · intro j p
    rw [e,Rel.snoc]
    by_cases f : b = j
    · subst j
      exact .inr (by simpa)
    rw [ite_eq_right f]
    exact .inl (w.owner _ ((w.present b j).mp p |>.resolve_left (Ne.symm f)))
  intro j k p
  rw [w.present,e]
  rcases Rel.snoc.mp p with t|t
  · obtain ⟨v₀,b₀⟩ := w.covers t
    refine ⟨.inr v₀,?_⟩
    split
    · next h =>
      subst j
      have := (w.exact _).mp v₀
      omega
    exact b₀
  rw [a] at t
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Prod.mk.inj t).2
  exact ⟨.inl rfl,by simp⟩

end GMP.Search.Screen

/-!
# Checked sparse insertion and replacement
-/

namespace GMP.Search.Screen

open GMP.Cost GMP.Queries.Digit

variable {X U : Type} {J : Judge X U} {x : X} {i j b k n h r d c m : ℕ}
  {a : Array U} {s s' : Sparse} {v v' q t : Array ℕ} {f : U → Record}
  {u : U} {l l' : List U}

abbrev Input := (ℕ × ℕ) × ListData

def fresh (p : Input) : Run ListData :=
  Cost.bind (Cost.frame Sparse.setAt ((p.2.2,p.1.1),p.2.1,p.1)) fun t =>
  Cost.frame Cost.appendCell (t.2,t.1)

def renew (p : Input) : Run ListData :=
  Cost.bind (Cost.frame Sparse.setAt (p.2.2,p.2.1,p.1)) fun t =>
  ret (t.2,t.1)

def write (p : Input) : Run ListData :=
  Cost.bind (Sparse.probe (p.2.1,p.1.1)) fun d =>
  Cost.bind (Cost.add p.1.2 1) fun n =>
  Cost.branch (Cost.eq d 0)
    (fun _ => fresh ((p.1.1,n),p.2))
    (fun _ => Cost.branch (Cost.lt n d)
      (fun _ => renew ((p.1.1,n),p.2))
      (fun _ => ret p.2))

theorem fresh_checked : Checked Bit fresh := by
  certify_cost [Sparse.setAt_checked (F:=Bit),Pouch.appendA .index]
theorem renew_checked : Checked Bit renew := by
  certify_cost [Sparse.setAt_checked (F:=Bit),Pouch.appendA .index]
theorem write_checked : Checked Bit write := by
  certify_cost [Sparse.probe_checked (F:=Bit),fresh_checked,renew_checked]

theorem write_spec (w : Packed f l n s v) (a : f u = (true,b,i)) (r : b < n) :
    let z := write ((b,i),s,v)
    Packed f (l++[u]) n z.1.1 z.1.2 ∧ z.2 ≤ 75 := by
  have m := Sparse.cost_setAt (show b < s.size by rwa [w.size]) (i+1)
  simp only [write,Cost.bind,Sparse.probe_eq,Cost.add]
  simp only [Cost.branch,Cost.bind,Cost.eq,Cost.lt,
    decide_eq_true_eq,fresh,renew,Cost.frame,ret,m,Cost.appendCell]
  by_cases e : s.value b = 0
  · rw [ite_eq_left e]
    have p := w.change a r (.inl e)
    rw [insert,ite_eq_left e] at p
    exact ⟨p,by norm_num⟩
  rw [ite_eq_right e]
  by_cases k : i+1 < s.value b
  · rw [ite_eq_left k]
    have p := w.change a r (.inr k)
    rw [insert,ite_eq_right e] at p
    exact ⟨p,by norm_num⟩
  rw [ite_eq_right k]
  refine ⟨w.skip ?_,by norm_num⟩
  intro j h y
  rw [a] at y
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Prod.mk.inj y).2
  exact ⟨e,le_of_not_gt k⟩

end GMP.Search.Screen

/-!
# The first pass charges each record once
-/

namespace GMP.Search.Screen

open GMP.Cost GMP.Queries.Digit

variable {X U : Type} {J : Judge X U} {x : X} {i j b k n h r d c m : ℕ}
  {a : Array U} {s s' : Sparse} {v v' q t : Array ℕ} {f : U → Record}
  {u : U} {l l' : List U}

def tick (J : Judge X U) (z : U × Stage X) : Run (Stage X) :=
  Cost.bind (J.probe (z.2.1,z.1)) fun r =>
  Cost.branch (ret r.1)
    (fun _ => Cost.frame write (z.2.1,r.2,z.2.2))
    (fun _ => ret z.2)

theorem tick_checked (J : Judge X U) : Checked Bit (tick J) := by
  certify_cost [J.checked,write_checked]

attribute [local irreducible] write

theorem tick_spec (w : Packed (J.see x) l n s v) (a : Legal (J.see x) n u) :
    ∃ s' v' c, tick J (u,x,s,v) = ((x,s',v'),c) ∧
      Packed (J.see x) (l++[u]) n s' v' ∧ c ≤ 427 := by
  have k := J.price (x,u)
  generalize e : J.probe (x,u) = t at k
  obtain ⟨⟨d,b,i⟩,h⟩ := t
  have y : J.see x u = (d,b,i) := congrArg Prod.fst e
  change h ≤ 350 at k
  cases d
  · refine ⟨s,v,h+(0+0+1)+1,?_,w.skip ?_,by omega⟩
    · simp only [tick,e,Cost.bind,Cost.branch,ret,Bool.false_eq_true,ite_false]
    simp [y]
  simp only [Legal,y] at a
  obtain ⟨p,r⟩ := write_spec w y (a trivial)
  refine ⟨_,_,h+(0+(write ((b,i),s,v)).2+1)+1,?_,p,by omega⟩
  simp only [tick,e,Cost.bind,Cost.frame,Cost.branch,ret,ite_true]

theorem sequence (w : Packed (J.see x) l n s v) (a : ∀ u ∈ l', Legal (J.see x) n u) :
    ∃ s' v' c, Each.applyAll (tick J) l' (x,s,v) = ((x,s',v'),c) ∧
      Packed (J.see x) (l++l') n s' v' ∧ c ≤ 428*l'.length := by
  induction l' generalizing l s v with
  | nil => exact ⟨_,_,0,rfl,by simpa,le_rfl⟩
  | cons u us ih =>
    obtain ⟨s',v',d,h,y,t⟩ := tick_spec w (a _ (.head _))
    obtain ⟨s₁,v₁,c,e,p,r⟩ := ih y (fun u m => a _ (.tail _ m))
    refine ⟨s₁,v₁,d+c+1,?_,?_,?_⟩
    · simp only [Each.applyAll,Cost.bind,h,e]
    · simpa using p
    rw [List.length_cons,Nat.mul_succ]
    omega

end GMP.Search.Screen

/-!
# Reading only the occupied sparse positions
-/

namespace GMP.Search.Screen

open GMP.Cost GMP.Queries.Digit

variable {X U : Type} {J : Judge X U} {x : X} {i j b k n h r d c m : ℕ}
  {a : Array U} {s s' : Sparse} {v v' q t : Array ℕ} {f : U → Record}
  {u : U} {l l' : List U}

def pass (J : Judge X U) := Each.run (tick J) J.default

def pack (J : Judge X U) (z : ℕ × X × Array U) : Run (Stage X) :=
  Cost.bind (Cost.frame Sparse.reserve (z.2,z.1)) fun q =>
  Cost.bind (Cost.extend q 0 0) fun t =>
  Cost.bind (pass J (t.1.1.2,t.1.1.1,t.1.2,t.2)) fun w =>
  ret w.2

theorem pass_checked (J : Judge X U) : Checked Bit (pass J) :=
  Each.checked J.scalar (tick_checked J) _
theorem pack_checked (J : Judge X U) : Checked Bit (pack J) := by
  certify_cost [Sparse.reserve_checked (F:=Bit),pass_checked J]

theorem pack_spec (k : ∀ u ∈ a, Legal (J.see x) n u) :
    ∃ s v c, pack J (n,x,a) = ((x,s,v),c) ∧
      Packed (J.see x) a.toList n s v ∧ c ≤ 14+431*a.size := by
  have z : ∀ u ∈ a.toList, Legal (J.see x) n u := by simpa
  obtain ⟨s,v,c,t,p,h⟩ := sequence (Packed.empty _ _) z
  simp only [List.nil_append] at p
  refine ⟨_,_,6+(1+(c+4+3*a.size+0+1)+1)+1,?_,p,?_⟩
  · simp only [pack,Cost.bind,Cost.frame,Sparse.reserve_cost,Cost.extend,Cost.alloc,
      Array.replicate_zero,pass,Each.run_eq,t,ret]
  rw [Array.length_toList] at h
  omega

def take (z : ℕ × ListData) : Run ListData :=
  Cost.bind (Sparse.probe (z.2.1,z.1)) fun p =>
  Cost.bind (Cost.sub p 1) fun i =>
  Cost.frame Cost.appendCell (z.2.1,z.2.2,i)

theorem take_checked : Checked Bit take := by
  certify_cost [Sparse.probe_checked (F:=Bit),Pouch.appendA .index]

def extract := Each.run take 0
theorem extract_checked : Checked Bit extract := Each.checked .index take_checked _

def order (s : Sparse) (b : ℕ) := s.value b - 1

theorem extract_list (s : Sparse) (v : Array ℕ) (l : List ℕ) :
    Each.applyAll take l (s,v) = ((s,v ++ (l.map (order s)).toArray),32*l.length) := by
  induction l generalizing v with
  | nil => simp [Each.applyAll,ret]
  | cons i l ih =>
    have e : v.push (order s i) ++ (l.map (order s)).toArray =
        v ++ ((i::l).map (order s)).toArray := by apply Array.ext'; simp
    rw [Each.applyAll,show take (i,s,v) = ((s,v.push (order s i)),31) from rfl]
    simp only [Cost.bind,ih,e,List.length_cons,Prod.mk.injEq,true_and]
    omega

end GMP.Search.Screen

/-!
# Sorting the distinct surviving keys by scalar comparisons
-/

namespace GMP.Search.Screen

open GMP.Cost GMP.Queries.Digit

variable {X U : Type} {J : Judge X U} {x : X} {i j b k n h r d c m : ℕ}
  {a : Array U} {s s' : Sparse} {v v' q t : Array ℕ} {f : U → Record}
  {u : U} {l l' : List U}

def read (s : Sparse) (v : Array ℕ) := (v.toList.map (order s)).toArray

theorem extract_eq (s : Sparse) (v : Array ℕ) :
    extract (v,s,#[]) = ((v,s,read s v),4+35*v.size) := by
  rw [extract,Each.run_eq,extract_list]
  simp only [Array.empty_append,Array.length_toList,read,Prod.mk.injEq,true_and]
  omega

theorem Packed.limit (w : Packed f l n s v) : v.size ≤ n := by
  have h : v.toList.toFinset ⊆ Finset.range n := by
    intro b k
    exact Finset.mem_range.mpr (w.range b (by simpa using k))
  have e := Finset.card_le_card h
  simpa only [List.toFinset_card_of_nodup w.unique,Array.length_toList,Finset.card_range] using e

def rate (n : ℕ) := 74+40*Time.width n

theorem sort_cost (w : Packed f l n s v) :
    (Tournament.sort (read s v)).2 ≤ 30+v.size*rate n := by
  have g := (Tournament.sort_spec (read s v)).2
  simp only [Tournament.cost,read,List.size_toArray,List.length_map,Array.length_toList] at g
  exact g.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Time.width_mono w.limit)) _)) _)

def run (J : Judge X U) (z : ℕ × X × Array U) : Run (X × Array ℕ) :=
  Cost.bind (pack J z) fun g =>
  Cost.bind (Cost.extend g 0 0) fun h =>
  Cost.bind (Cost.frame extract (h.1.1,h.1.2.2,h.1.2.1,h.2)) fun r =>
  Cost.frame Tournament.sort (r.1,r.2.2.2)

theorem run_checked (J : Judge X U) : Checked Bit (run J) := by
  certify_cost [pack_checked J,extract_checked,Tournament.sort_checked]

def rows (s : Sparse) (v : Array ℕ) := (Tournament.sort (read s v)).1

theorem runs (k : ∀ u ∈ a, Legal (J.see x) n u) :
    ∃ s v c, run J (n,x,a) = ((x,rows s v),c) ∧
      Packed (J.see x) a.toList n s v ∧ c ≤ 52+466*a.size+v.size*rate n := by
  obtain ⟨s,v,i,e,w,h⟩ := pack_spec k
  let j := (Tournament.sort (read s v)).2
  refine ⟨s,v,i+(1+(4+35*v.size+j+1)+1)+1,?_,w,?_⟩
  · simp only [run,Cost.bind,Cost.frame,Cost.extend,Cost.alloc,Array.replicate_zero,e,
      extract_eq,rows,j]
  have h₁ : j ≤ 30+v.size*rate n := sort_cost w
  have h₂ := w.short
  rw [Array.length_toList] at h₂
  omega

end GMP.Search.Screen

/-!
# The output contains one minimum per occupied class
-/

namespace GMP.Search.Screen

open GMP.Cost GMP.Queries.Digit

variable {X U : Type} {J : Judge X U} {x : X} {i j b k n h r d c m : ℕ}
  {a : Array U} {s s' : Sparse} {v v' q t : Array ℕ} {f : U → Record}
  {u : U} {l l' : List U}

structure Holds (f : U → Record) (l : List U) (n : ℕ) (q : Array ℕ) : Prop where
  small : q.size ≤ l.length
  bounded : q.size ≤ n
  sorted : q.toList.Pairwise (· ≤ ·)
  record : ∀ i ∈ q, ∃ b, Rel f l b i
  minimum : ∀ ⦃b i⦄, Rel f l b i → ∃ j ∈ q, j ≤ i ∧ Rel f l b j
  count : ∀ h : ℕ → ℕ, (∀ ⦃b i⦄, Rel f l b i → h i = b) →
    (q.toList.map h).toFinset.card = q.size

theorem permutation (s : Sparse) (v : Array ℕ) :
    (rows s v).toList.Perm (v.toList.map (order s)) := by
  simpa only [rows,read,List.toList_toArray] using Tournament.perm (read s v)

theorem size (s : Sparse) (v : Array ℕ) : (rows s v).size = v.size := by
  simpa using (permutation s v).length_eq

theorem member (s : Sparse) (v : Array ℕ) (i : ℕ) :
    i ∈ rows s v ↔ ∃ b ∈ v, order s b = i := by
  simpa using (permutation s v).mem_iff (a:=i)

theorem Packed.result (w : Packed f l n s v) : Holds f l n (rows s v) := by
  refine ⟨by rw [Screen.size]; exact w.short,by rw [Screen.size]; exact w.limit,
    Tournament.sorted _,?_,?_,?_⟩
  · intro i h
    obtain ⟨b,k,rfl⟩ := (member _ _ _).mp h
    exact ⟨b,w.owner b k⟩
  · intro b i h
    obtain ⟨k,r⟩ := w.covers h
    exact ⟨_,(member _ _ _).mpr ⟨b,k,rfl⟩,by unfold order; omega,w.owner b k⟩
  intro h k
  have e : (v.toList.map (order s)).map h = v.toList := by
    rw [List.map_map]
    exact List.map_congr_left (fun b m => k (w.owner _ (by simpa using m))) |>.trans (List.map_id _)
  have r := ((permutation s v).map h).nodup_iff.mpr (show ((v.toList.map (order s)).map h).Nodup from e.symm ▸ w.unique)
  rw [List.toFinset_card_of_nodup r,List.length_map,Array.length_toList]

theorem run_spec (k : ∀ u ∈ a, Legal (J.see x) n u) :
    ∃ q c, run J (n,x,a) = ((x,q),c) ∧ Holds (J.see x) a.toList n q ∧
      c ≤ 52+466*a.size+q.size*rate n := by
  obtain ⟨s,v,c,e,h,w⟩ := runs k
  exact ⟨_,_,e,h.result,by rwa [size]⟩

end GMP.Search.Screen

