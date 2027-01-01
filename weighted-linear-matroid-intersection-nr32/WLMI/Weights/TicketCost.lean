import WLMI.Weights.Volume

/-! # Sparse incidence lists and the remaining loop budget -/
noncomputable section
namespace WLMI.Ball
open Finset Function Model Model.Build
variable {K X : Type} [Field K] [DecidableEq K] {m n : ℕ}

abbrev Neighbors (m n : ℕ) := Fin m → List (Fin n)

def hit (G : Graph m n) (i : Fin m) (e : Fin n) :=
  decide ((G e).1 = i) || decide ((G e).2 = i)

def incident (G : Graph m n) : Neighbors m n :=
  fun i => (List.finRange n).filter (hit G i)

theorem incident_iff {G : Graph m n} {i e} :
    e ∈ incident G i ↔ (G e).1 = i ∨ (G e).2 = i := by simp [incident,hit]

theorem incident_unique (G : Graph m n) (i) : (incident G i).Nodup :=
  (List.nodup_finRange _).filter _

theorem incident_count (G : Graph m n) : ∑ i, (incident G i).length ≤ 2*n := by
  have he i : (incident G i).length =
      ∑ e, if (G e).1 = i ∨ (G e).2 = i then 1 else 0 := by
    rw [← List.toFinset_card_of_nodup (incident_unique G i),← sum_filter]
    simp [show (incident G i).toFinset = (univ.filter fun e => (G e).1 = i ∨ (G e).2 = i) by
      ext; simp [incident_iff]]
  simp_rw [he]
  rw [sum_comm]
  have hb (e : Fin n) : ∑ i, (if (G e).1 = i ∨ (G e).2 = i then 1 else 0) ≤ 2 := by
    apply le_trans (b:=∑ i, ((if (G e).1 = i then 1 else 0) + (if (G e).2 = i then 1 else 0)))
    · apply sum_le_sum; intro i _; split_ifs <;> grind
    · simp [sum_add_distrib]
  exact (sum_le_sum (fun e _ => hb e)).trans (by simp [mul_comm])

def incidentCode : Build K (@incident m n) (200*(m+1)*(n+1)) := by
  apply Build.limit
  · apply Build.equal (f:=fun G : Graph m n => fun i =>
      (List.finRange n).foldr (fun e l => if hit G i e then e::l else l) [])
    · apply table
      apply Build.fold
      · exact atom .emptyList
      · apply Build.branch
        · unfold hit; chrom
        · apply push <;> chrom
        · chrom
    · intro G; funext i
      unfold incident
      induction List.finRange n with
      | nil => rfl
      | cons e l ih => simp [List.filter_cons,ih]
  · norm_num; ring_nf; omega

def enumerateCode : Build K (fun _ : X => List.finRange m) (3+20*m) := by
  apply Build.limit
  · apply Build.equal (f:=fun _ : X => (List.finRange m).foldr List.cons [])
    · apply Build.fold (g:=fun _ => List.cons)
      · exact atom .emptyList
      · exact push (atom .snd).proj₁ (atom .snd).proj₂
    · simp
  · omega

def due (G : Graph m n) (f : Labels m n) :=
  ∑ i, if (f i).isSome then 0 else (incident G i).length + 1

theorem due_entry {f : Labels m n} {i : Fin m} (G : Graph m n) (a : Mark m n)
    (hi : f i = none) : due G f = (incident G i).length + 1 + due G (update f i (some a)) := by
  have h : (incident G i).length + 1 =
      ∑ j : Fin m, if j = i then (incident G j).length+1 else 0 := by simp
  rw [due,due,h,← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  by_cases he : j = i <;> simp [he,hi]

def Cover (f : Labels m n) (l : List (Fin m)) := ∀ i, f i = none → i ∈ l

theorem Cover.skip {f : Labels m n} {i : Fin m} {l : List (Fin m)} (h : Cover f (i::l))
    (hi : occupied f i) : Cover f l := by
  intro j hj
  obtain rfl|hj' := List.mem_cons.mp (h j hj)
  · simp [occupied,hj] at hi
  · exact hj'

theorem Cover.keep {f : Labels m n} {i : Fin m} {l : List (Fin m)}
    (h : Cover f l) (z : Mark m n) : Cover (update f i (some z)) l := by
  intro j hj
  by_cases he : j = i
  · simp [he] at hj
  · exact h j (by simpa [he] using hj)

theorem Cover.join {f : Labels m n} {i : Fin m} {l : List (Fin m)}
    (h : Cover f (i::l)) (z : Mark m n) : Cover (update f i (some z)) l :=
  (h.keep (i:=i) z).skip (by simp [occupied])

end WLMI.Ball
end

/-! # A bounded loop for sparse region growth -/
noncomputable section
namespace WLMI.Ball
open Finset Function
variable {K : Type} [Field K] [DecidableEq K] {m n t a c b : ℕ}

abbrev Book (K : Type) [Field K] [DecidableEq K] (m n t a : ℕ) :=
  Buffer.Store K (Seat m n) m t a
abbrev Line (K : Type) [Field K] [DecidableEq K] (m n c b : ℕ) :=
  Fast.TreeCost K (Event m n) n c b
abbrev Info (m n : ℕ) := Graph m n × Wt n × Wt n
abbrev Stars (m _n : ℕ) := Root m × ℝ × ℝ × List (Fin m)
abbrev Supply (m n : ℕ) := Info m n × Neighbors m n × ℝ

variable (B : Book K m n t a) (T : Line K m n c b)
abbrev Context := Supply m n × T.Data
abbrev Front := T.Data × ℝ
abbrev Cursor := (B.Data × Stars m n) × Front T × B.Data × Path n

def look (I : Info m n) (r : Root m) (d : B.Data) (e : Fin n) :=
  events I.1 I.2.1 I.2.2 r (B.get d) e

def change (I : Info m n) (y : Cursor B T) (e : Fin n) (l : Path n) : Cursor B T :=
  let u := look B I y.1.2.1 y.2.2.1 e
  let v := look B I y.1.2.1 y.1.1 e
  (y.1,(T.alter y.2.1.1 e v,y.2.1.2+amount v-amount u),y.2.2.1,l)

def attach (N : Neighbors m n) (d : B.Data) (q : Front T) (s : Stars m n)
    (i : Fin m) (z : Mark m n) : Cursor B T :=
  ((B.set d i (some z),s),q,d,N i)

def rest (Z : T.Data) (d : B.Data) (l : List (Fin m)) : Cursor B T :=
  ((d,none,0,0,l),(Z,0),d,[])

def enter (Z : Context T) (d : B.Data) (l : List (Fin m)) : Cursor B T ⊕ B.Data :=
  match l with
  | [] => .inr d
  | i::u => .inl (if (B.get d i).isSome then rest B T Z.2 d u
      else attach B T Z.1.2.1 d (Z.2,0) (some i,0,1,u) i (blank n i))

def grow (Z : Context T) (y : Cursor B T) : Cursor B T :=
  let s := y.1.2
  let q := y.2.1
  match T.win q.1 with
  | none => rest B T Z.2 y.1.1 s.2.2.2
  | some x =>
    let V' := s.2.2.1+(real x.1-s.2.1)*q.2
    if q.2 ≤ Z.1.2.2*V' then rest B T Z.2 y.1.1 s.2.2.2
    else attach B T Z.1.2.1 y.1.1 q (s.1,real x.1,V',s.2.2.2) x.2.1 x.2.2

def freshStep (Z : Context T) (y : Cursor B T) : Cursor B T ⊕ B.Data :=
  if y.1.2.1.isSome then .inl (grow B T Z y)
  else enter B T Z y.1.1 y.1.2.2.2.2

def action (Z : Context T) (y : Cursor B T) : Cursor B T ⊕ B.Data :=
  match y.2.2.2 with
  | [] => freshStep B T Z y
  | e::l => .inl (change B T Z.1.1 y e l)

def queue (p : Fin n → Appointment m n) : Front T :=
  (T.load p, ∑ e, amount (p e))

def pending (I : Info m n) (s : Stars m n) (f : Labels m n) :=
  events I.1 I.2.1 I.2.2 s.1 f

def stage (I : Info m n) (s : Stars m n) (f : Labels m n) : Cursor B T :=
  ((B.load f,s),queue T (pending I s f),B.load f,[])

def init (X : Supply m n) : Context T := (X,T.load (fun _ => none))
def fixed (G : Graph m n) (w u : Wt n) (R : ℝ) := init T ((G,w,u),incident G,R)

theorem empty_queue : queue T (fun _ => none) = (T.load (fun _ => none),0) := by
  simp [queue]

theorem rest_eq (I : Info m n) (f : Labels m n) (l : List (Fin m)) :
    rest B T (T.load (fun _ => none)) (B.load f) l = stage B T I (none,0,0,l) f := by
  simp [rest,stage,pending,empty_queue,show events I.1 I.2.1 I.2.2 none f = fun _ => none from
    funext (quiet I.1 I.2.1 I.2.2 f)]

theorem width_edit (p : Fin n → Appointment m n) (e : Fin n) (z : Appointment m n) :
    (∑ j, amount (update p e z j)) = (∑ j, amount (p j)) + amount z - amount (p e) := by
  rw [← univ.add_sum_erase _ (mem_univ e), ← univ.add_sum_erase (fun j => amount (p j)) (mem_univ e)]
  have he : ∑ j ∈ univ.erase e, amount (update p e z j) = ∑ j ∈ univ.erase e, amount (p j) :=
    sum_congr rfl fun j hj => by rw [update_of_ne (mem_erase.mp hj).1]
  rw [he,update_self]; ring

theorem update_all (Z : Context T) (s : Stars m n) (f g : Labels m n)
    (p : Fin n → Appointment m n) (l : Path n) (k : ℕ)
    (hl : l.Nodup)
    (h₁ : ∀ e ∈ l, p e = pending Z.1.1 s f e)
    (h₂ : ∀ e ∉ l, p e = pending Z.1.1 s g e) :
    loop (action B T Z) (k+l.length) ((B.load g,s),queue T p,B.load f,l) =
      loop (action B T Z) k ((B.load g,s),queue T (pending Z.1.1 s g),B.load f,[]) := by
  induction l generalizing p with
  | nil =>
    rw [show p = pending Z.1.1 s g from funext fun e => h₂ e (by simp)]
    rfl
  | cons e l ih =>
    obtain ⟨he,hl'⟩ := List.nodup_cons.mp hl
    rw [List.length_cons,← Nat.add_assoc,loop]
    have ht := ih (update p e (pending Z.1.1 s g e)) hl' (by
      intro i hi
      rw [update_of_ne (by grind : i ≠ e)]
      exact h₁ _ (by simp [hi])) (by
      intro i hi
      by_cases he' : i = e
      · simp [he']
      · rw [update_of_ne he']
        exact h₂ _ (by simp [he',hi]))
    simp only [action,change,look,B.read_all,queue,T.set]
    simp only [queue,width_edit,h₁ e (by simp)] at ht
    exact ht

theorem attach_eq (G : Graph m n) (w u : Wt n) (R : ℝ) (s : Stars m n) (f : Labels m n)
    (i : Fin m) (z : Mark m n) (k : ℕ) :
    loop (action B T (fixed T G w u R)) (k+(incident G i).length)
      (attach B T (incident G) (B.load f) (queue T (pending (G,w,u) s f)) s i z) =
    loop (action B T (fixed T G w u R)) k
      (stage B T (G,w,u) s (update f i (some z))) := by
  let Z := fixed T G w u R
  unfold attach
  rw [B.write]
  refine (update_all B T Z s f (update f i (some z)) _ _ k (incident_unique G i)
    (fun _ _ => rfl) (by
      intro e he
      rw [incident_iff,not_or] at he
      simp only [pending,Z,fixed,init,events,update_of_ne he.1,update_of_ne he.2])).trans ?_
  cases k with
  | zero => rfl
  | succ k => simp only [loop,action,stage,freshStep,grow]; rfl

end WLMI.Ball
end

/-! # Coverage, termination and budget for a whole partition -/
noncomputable section
namespace WLMI.Ball
open Finset Function
variable {K : Type} [Field K] [DecidableEq K] {m n t a c b : ℕ}
  {G : Graph m n} {w u : Wt n} {h R V d : ℝ} {k : ℕ} {i : Fin m}
  {l : List (Fin m)} {f : Labels m n}

def empty (m n : ℕ) : Labels m n := fun _ => none
def work (G : Graph m n) (s : Stars m n) (f : Labels m n) :=
  due G f + 2*s.2.2.2.length + (if s.1.isSome then 1 else 0)
def fuel (m n : ℕ) := 3*m+2*n+1
def Good (G : Graph m n) (w u : Wt n) (h R : ℝ) (s : Stars m n) (f : Labels m n) :=
  Cover f s.2.2.2 ∧
  match s.1 with
  | none => Idle G w u h R f s.2.2.2.length
  | some i => Active G w u h R f s.2.2.2.length (some i) s.2.1 s.2.2.1

def Done (G : Graph m n) (w u : Wt n) (h R : ℝ) (f : Labels m n) :=
  Cover f [] ∧ Idle G w u h R f 0

theorem fresh_queue (hf : Forest G w u h f) (hi : f i = none) :
    events G w u (some i) f = fun _ => none := by
  have he j a (hj : f j = some a) : i ≠ a.1 := by
    intro h'
    have ho := hf.root hj
    simp [occupied,← h',hi] at ho
  funext e
  unfold events
  cases ha : f (G e).1 <;> cases hb : f (G e).2
  · rfl
  · simp [ticket,he _ _ hb]
  · simp [ticket,he _ _ ha]
  · rfl

variable (B : Book K m n t a) (T : Line K m n c b)

theorem optimal {p : Fin n → Appointment m n} {x}
    (h : T.win (T.load p) = some x) : ∀ e, late (real x.1) (p e) := by
  intro e z hz
  obtain ⟨y,hy,hl⟩ := T.lower hz
  rw [h,Option.some.injEq] at hy
  subst y
  exact real_mono hl

theorem zero_width {r : Root m} (hh : T.win (T.load (events G w u r f)) = none) :
    width G w u r f = 0 := by
  apply sum_eq_zero
  intro i _
  cases he : events G w u r f i with
  | none => rfl
  | some z => obtain ⟨_,ha,_⟩ := T.lower he; rw [hh] at ha; contradiction

theorem run (hr : Rate m u h R) (s : Stars m n)
    (hg : Good G w u h R s f) (hk : work G s f < k) :
    ∃ g, Done G w u h R g ∧ loop (action B T (fixed T G w u R)) k
      (stage B T (G,w,u) s f) = some (B.load g) := by
  induction k using Nat.strong_induction_on generalizing s f with
  | h k ih =>
    cases k with
    | zero => omega
    | succ k =>
      obtain ⟨r,d,V,l⟩ := s
      obtain ⟨hcov,hok⟩ := hg
      cases r with
      | none =>
        change Idle G w u h R f l.length at hok
        simp only [work,Option.isSome_none,Bool.false_eq_true,ite_false] at hk
        cases l with
        | nil => exact ⟨f,⟨hcov,hok⟩,rfl⟩
        | cons i l =>
          rw [List.length_cons] at hok hk
          simp only [loop,stage,action,freshStep,Option.isSome_none,Bool.false_eq_true,ite_false,
            enter,B.read]
          cases hi : f i with
          | some z =>
            simp only [Option.isSome_some,ite_true]
            obtain ⟨g,hg,he⟩ := ih k (by omega) (f:=f) (none,0,0,l)
              ⟨hcov.skip (by simp [occupied,hi]),hok.skip hr⟩ (by simp [work]; omega)
            exact ⟨g,hg,(rest_eq B T (G,w,u) f l ▸ he)⟩
          | none =>
            simp only [Option.isSome_none,Bool.false_eq_true,ite_false]
            let y : Stars m n := (some i,0,1,l)
            let z := blank n i
            let u' := update f i (some z)
            have heq := due_entry G z hi
            have hu : work G y u' < k-(incident G i).length := by
              simp [work,y,u']; omega
            obtain ⟨g,hg,he⟩ := ih _ (by omega : k-(incident G i).length < k+1)
              y (f:=u') ⟨hcov.join z,hok.begin hr hi⟩ hu
            refine ⟨g,hg,?_⟩
            have hh := attach_eq B T G w u R y f i z (k-(incident G i).length)
            rw [Nat.sub_add_cancel (by omega),
              show pending (G,w,u) y f = fun _ => none from fresh_queue hok.forest hi,
              empty_queue] at hh
            exact hh.trans he
      | some i =>
        change Active G w u h R f l.length (some i) d V at hok
        simp only [work,Option.isSome_some,ite_true] at hk
        let q := events G w u (some i) f
        have finish (hs : Idle G w u h R f l.length) :
            ∃ g, Done G w u h R g ∧ loop (action B T (fixed T G w u R)) k
              (rest B T (T.load (fun _ => none)) (B.load f) l) = some (B.load g) := by
          rw [rest_eq B T (G,w,u)]
          exact ih k (by omega) (none,0,0,l) ⟨hcov,hs⟩ (by simp [work]; omega)
        simp only [loop,stage,action,freshStep,Option.isSome_some,ite_true,grow,pending]
        simp only [show (queue T (events G w u (some i) f)).1 = T.load q from rfl,
          show (queue T (events G w u (some i) f)).2 = width G w u (some i) f from rfl,
          show (fixed T G w u R).1.2.2 = R from rfl]
        cases hx : T.win (T.load q) with
        | none =>
          apply finish
          apply hok.endBall hr hok.ready
          rw [zero_width T hx]
          have hv := (Real.exp_pos _).le.trans hok.grows
          simpa using mul_nonneg hr.pos.le hv
        | some x =>
          obtain ⟨e,he⟩ := T.member hx
          have ht : Future G w u (some i) f (real x.1) := optimal T hx
          dsimp only
          split
          · rename_i hh; exact finish (hok.endBall hr ht hh)
          · rename_i hh
            have hc := hok.resume hr he ht (lt_of_not_ge hh)
            let y : Stars m n := (some i,real x.1,V+(real x.1-d)*width G w u (some i) f,l)
            obtain ⟨hi,_⟩ := enters he hok.forest
            have heq := due_entry G x.2.2 hi
            have hl : work G y (update f x.2.1 (some x.2.2)) < k-(incident G x.2.1).length := by
              simp [work,y]; omega
            obtain ⟨g,hg,hh'⟩ := ih (k-(incident G x.2.1).length) (by omega) y ⟨hcov.keep _,hc⟩ hl
            have ht' := attach_eq B T G w u R y f x.2.1 x.2.2 (k-(incident G x.2.1).length)
            rw [Nat.sub_add_cancel (by omega)] at ht'
            exact ⟨g,hg,ht'.trans hh'⟩

def start (Z : Context T) : Cursor B T :=
  rest B T Z.2 (B.load (empty m n)) (List.finRange m)

def exec (Z : Context T) : Labels m n :=
  B.get ((loop (action B T Z) (fuel m n) (start B T Z)).getD (B.load (empty m n)))

def partition (X : Supply m n) := exec B T (init T X)

theorem partition_ok (hr : Rate m u h R) :
    Done G w u h R (partition B T ((G,w,u),incident G,R)) := by
  have hg : Good G w u h R (none,0,0,List.finRange m) (empty m n) := by
    constructor
    · intro i _; simp
    · change Idle G w u h R (empty m n) (List.finRange m).length
      rw [List.length_finRange]
      exact begin_idle G w u h R
  have hk : work G (none,0,0,List.finRange m) (empty m n) < fuel m n := by
    simp [work,due,empty,fuel,sum_add_distrib]
    have := incident_count G
    omega
  obtain ⟨g,hg,he⟩ := run B T hr _ hg hk
  have hx : start B T (fixed T G w u R) = stage B T (G,w,u) (none,0,0,List.finRange m)
      (empty m n) := rest_eq B T _ _ _
  change Done G w u h R (exec B T (fixed T G w u R))
  rw [exec,hx,he,Option.getD_some,B.read_all]
  exact hg

end WLMI.Ball
end

/-! # Cost of creating and updating a priority-queue entry -/
noncomputable section
namespace WLMI.Ball
open Model Model.Build
variable {K X Y : Type} [Field K] [DecidableEq K] {m n t a c b : ℕ}

def present {f : X → Option Y} (p : Build K f a) :
    Build K (fun x => (f x).isSome) (a+4) :=
  (casesO (g:=fun _ _ => true) p (atom .no) (atom .yes)).equal
    fun x => by cases f x <;> rfl

def amountCode {f : X → Option Y} (p : Build K f a) :
    Build K (fun x => amount (f x)) (a+7) :=
  branch (present p) (atom .one) (atom .zero)

abbrev Side (m n : ℕ) := Root m × Fin n × ℝ × ℝ × Fin m × Seat m n
def side (s : Side m n) :=
  match s.2.2.2.2.2 with
  | none => none
  | Option.some z => if s.1 = Option.some z.1 then
      announce s.2.2.2.2.1 (extend z s.2.1 s.2.2.1 s.2.2.2.1) else none

def sideCode : Build K (@side m n) 800 := by
  apply Build.limit
  · refine' (casesO (K:=K) (p:=fun s : Side m n => s.2.2.2.2.2)
      (f:=fun _ => none)
      (g:=fun s z => if s.1 = Option.some z.1 then
        announce s.2.2.2.2.1 (extend z s.2.1 s.2.2.1 s.2.2.2.1) else none) _ _ _).equal _
    rotate_left 3
    · chrom
    · chrom
    · simp only [announce,extend]
      chrom
      apply push <;> chrom
    · intro s; unfold side; cases s.2.2.2.2.2 <;> rfl
  · decide

abbrev Ask (m n : ℕ) := Root m × Fin n × ℝ × ℝ × (Fin m × Fin m) × Seat m n × Seat m n

def query (z : Ask m n) :=
  ticket z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1.1 z.2.2.2.2.1.2 z.2.2.2.2.2.1 z.2.2.2.2.2.2

def queryCode : Build K (@query m n) 1200 := by
  let a := fun z : Ask m n => (z.1,z.2.1,z.2.2.1,z.2.2.2.1,z.2.2.2.2.1.2,z.2.2.2.2.2.1)
  let b := fun z : Ask m n => (z.1,z.2.1,z.2.2.1,-z.2.2.2.1,z.2.2.2.2.1.1,z.2.2.2.2.2.2)
  apply Build.limit
  · apply Build.equal (f:=fun z : Ask m n => if z.2.2.2.2.2.1 = none then side (b z)
      else if z.2.2.2.2.2.2 = none then side (a z) else none)
    · apply Build.cond
      · chrom
      · apply Build.seq (f:=b) (q:=sideCode); unfold b; chrom
      · apply Build.cond
        · chrom
        · apply Build.seq (f:=a) (q:=sideCode); unfold a; chrom
        · chrom
    · intro z
      unfold query a b
      cases hx : z.2.2.2.2.2.1 <;> cases hy : z.2.2.2.2.2.2 <;> simp [side,ticket]
  · decide

variable (B : Book K m n t a) (T : Line K m n c b)

abbrev Read := Info m n × Root m × B.Data × Fin n

def lookCode : Build K (fun z : Read B => look B z.1 z.2.1 z.2.2.1 z.2.2.2)
    (1600+2*a) := by
  apply Build.limit
  · apply Build.seq (q:=queryCode) (f:=fun z : Read B =>
      (z.2.1,z.2.2.2,z.1.2.2 z.2.2.2,z.1.2.1 z.2.2.2,z.1.1 z.2.2.2,
        B.get z.2.2.1 (z.1.1 z.2.2.2).1,B.get z.2.2.1 (z.1.1 z.2.2.2).2))
    apply pair
    · chrom
    apply pair
    · chrom
    apply pair
    · chrom
    apply pair
    · chrom
    apply pair
    · chrom
    apply pair
    · apply Build.seq (q:=B.peek) (f:=fun z : Read B => (z.2.2.1,(z.1.1 z.2.2.2).1)); chrom
    · apply Build.seq (q:=B.peek) (f:=fun z : Read B => (z.2.2.1,(z.1.1 z.2.2.2).2)); chrom
  · omega

abbrev Change := Info m n × Cursor B T × Fin n × Path n

def changeCode : Build K (fun z : Change B T => change B T z.1 z.2.1 z.2.2.1 z.2.2.2)
    (7000+6*a+b) := by
  apply Build.limit
  · let z := atom (.snd (X:=Info m n) (Y:=Cursor B T × Fin n × Path n)) (K:=K)
    let y := z.proj₁
    let e := z.proj₂.proj₁
    let p := (pair (atom .fst) (pair y.proj₁.proj₂.proj₁ (pair y.proj₂.proj₂.proj₁ e))).seq
      (lookCode B)
    let q := (pair (atom .fst) (pair y.proj₁.proj₂.proj₁ (pair y.proj₁.proj₁ e))).seq (lookCode B)
    exact pair y.proj₁ (pair (pair ((pair y.proj₂.proj₁.proj₁ (pair e q)).seq T.change)
      (rsub (radd y.proj₂.proj₁.proj₂ (amountCode q)) (amountCode p)))
      (pair y.proj₂.proj₂.proj₁ z.proj₂.proj₂))
  · omega
end WLMI.Ball
end
