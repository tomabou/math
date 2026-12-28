import GMP.Time.Search.HubSort

/-!
# Two sparse lists per directed vertex
-/

namespace GMP.Search.Hub

open GMP.Cost GMP.Queries.Digit Street Pouch

variable {A : Type} {n i j k t : ℕ} {x : A} {s : Sheet A} {m : Sparse}
  {D D' : System} {L : Links} {a : Edges} {l : List Pair}

variable {B : Sheet ℕ} {g : ℕ → Bool} {v : Array ℕ} {F : Type} {e : F}

variable {guard : Guard F} {c p r : ℕ} {m' : Sparse} {a' : Edges} {v' : Array ℕ}

variable {u : Sparse} {q : Edges} {z : Array ℕ} {p₀ : Pair}

variable {T T' : Links} {i₀ i₁ j₀ j₁ : ℕ}

def Forward (B : Sheet ℕ) (L : Links) := ∀ i j, j ∈ B.rows i ↔ L i j

structure Web where
  front : Sheet ℕ
  back : Sheet ℕ

abbrev Fiber := Bags ℕ × Bags ℕ

def Web.data (z : Web) : Fiber := (z.front.data,z.back.data)

def Web.add (z : Web) (i j : ℕ) : Web := ⟨z.front.put i j,z.back.put j i⟩

def Web.extend (z : Web) (l : List Pair) := l.foldl (fun z x => z.add x.1 x.2) z

def listed (W : Web) (n : ℕ) := Ready W.front n ∧ Ready W.back n

structure Stored (W : Web) (D : System) : Prop where
  ready : listed W D.count
  forward : Forward W.front D.link
  reverse : Reverse W.back D.link

variable {W : Web} {P : Sparse}

def record (z : Pair × Fiber) :=
  Cost.bind (Cost.frame Pouch.put ((z.2.2,z.1),z.2.1,z.1)) fun t =>
  Cost.frame Pouch.put (t.2,t.1.1,t.1.2.2,t.1.2.1)

def recordAll := Each.run record (0,0)

theorem record_checked : Checked Bit record := by certify_cost [put_checked .index]

theorem recordAll_checked : Checked Bit recordAll := Each.checked (.pair .index .index) record_checked _

theorem listed.step (h : listed W n) (p : i < n) (q : j < n) : listed (W.add i j) n :=
  ⟨h.1.put p _,h.2.put q _⟩

theorem record_spec (h : listed W n) (p : i < n) (q : j < n) :
    record ((i,j),W.data) = ((W.add i j).data,265) := by
  simp only [record,Cost.bind,Cost.frame,Web.data,put_spec h.1 p,put_spec h.2 q]
  rfl

def Web.funds (n : ℕ) (W : Web) (P u : Sparse) :=
  credit n W.front P + credit n W.back u

theorem Web.funds_add (W : Web) (p : i < n) (q : j < n) (P u : Sparse) :
    funds n (W.add i j) P u ≤ funds n W P u + 2 := by
  have t := credit_put p W.front P j
  have v := credit_put q W.back u i
  simp only [funds,Web.add]
  omega

theorem records (h : listed W n) (e : ∀ x ∈ l, x.1 < n ∧ x.2 < n) (P u : Sparse) :
    Each.applyAll record l W.data = ((W.extend l).data,266*l.length) ∧
    listed (W.extend l) n ∧ Web.funds n (W.extend l) P u ≤ Web.funds n W P u + 2*l.length := by
  induction l generalizing W with
  | nil => exact ⟨rfl,h,le_rfl⟩
  | cons x l ih =>
    obtain ⟨p,q⟩ := e _ (.head _)
    obtain ⟨t,v,d⟩ := ih (h.step p q) (fun _ k => e _ (.tail _ k))
    have y := W.funds_add p q P u
    refine ⟨?_,v,?_⟩
    · simp only [Each.applyAll,record_spec h p q,Cost.bind,t,List.length_cons,Web.extend,
        List.foldl_cons,Prod.mk.injEq,true_and]
      omega
    change Web.funds n ((W.add _ _).extend l) P u ≤ _
    rw [List.length_cons]
    omega

end GMP.Search.Hub

/-!
# Exact incoming and outgoing support, including repeated edges
-/

namespace GMP.Search.Hub

open GMP.Cost GMP.Queries.Digit Street Pouch

variable {A : Type} {n i j k t : ℕ} {x : A} {s : Sheet A} {m : Sparse}
  {D D' : System} {L : Links} {a : Edges} {l : List Pair}

variable {B : Sheet ℕ} {g : ℕ → Bool} {v : Array ℕ} {F : Type} {e : F}

variable {guard : Guard F} {c p r : ℕ} {m' : Sparse} {a' : Edges} {v' : Array ℕ}

variable {u : Sparse} {q : Edges} {z : Array ℕ} {p₀ : Pair}

variable {T T' : Links} {i₀ i₁ j₀ j₁ : ℕ}

variable {W : Web} {P P' : Sparse}

theorem sheet_member {S : Sheet ℕ} :
    k ∈ (S.put i j).rows t ↔ k ∈ S.rows t ∨ (t,k) = (i,j) := by
  by_cases h : i = t
  · subst t
    simp [Sheet.put,cons_now,or_comm]
  simp [Sheet.put,cons_other _ _ h,Ne.symm h]

theorem extend_front (W : Web) (l : List Pair) :
    j ∈ (W.extend l).front.rows i ↔ j ∈ W.front.rows i ∨ (i,j) ∈ l := by
  induction l generalizing W with
  | nil => simp [Web.extend]
  | cons x l ih =>
    change j ∈ ((W.add x.1 x.2).extend l).front.rows i ↔ _
    rw [ih]
    simp only [Web.add,sheet_member,Prod.mk.eta,List.mem_cons,or_assoc]

theorem extend_back (W : Web) (l : List Pair) :
    i ∈ (W.extend l).back.rows j ↔ i ∈ W.back.rows j ∨ (i,j) ∈ l := by
  induction l generalizing W with
  | nil => simp [Web.extend]
  | cons x l ih =>
    rcases x with ⟨a,b⟩
    change i ∈ ((W.add a b).extend l).back.rows j ↔ _
    rw [ih]
    simp only [Web.add,sheet_member,Prod.mk.injEq,List.mem_cons,or_assoc,and_comm]

theorem recordAll_spec (e : D.Grows D' c L) (w : Stored W D) (s : Lists a.toList L)
    (P u : Sparse) : let W' := W.extend a.toList
    recordAll (a,W.data) = ((a,W'.data),4+269*a.size) ∧
    Stored W' D' ∧ Web.funds D'.count W' P u ≤ Web.funds D.count W P u + 2*a.size := by
  have n : D'.count = D.count := by rw [System.count,System.count,e.same]
  have g : ∀ x ∈ a.toList, x.1 < D.count ∧ x.2 < D.count := by
    intro x h
    obtain ⟨p,q⟩ := e.after.ends (new_edge e ((s _ _).mp h))
    rw [← n]
    exact ⟨e.after.on_bound p,e.after.on_bound q⟩
  obtain ⟨y,l,m⟩ := records w.ready g P u
  rw [Array.length_toList] at y m
  refine ⟨?_,⟨by rwa [n],?_,?_⟩,by rwa [n]⟩
  · simp only [recordAll,Each.run_eq,y,Prod.mk.injEq,true_and]
    omega
  · intro i j
    rw [extend_front,w.forward _ _,s,e.links]
  intro i j
  rw [extend_back,w.reverse _ _,s,e.links]

def recordInstall (z : ((Dimensions × Edges) × Sparse) × Fiber) : Run ((Edges × Sparse) × Fiber) :=
  Cost.bind (Cost.frame install (z.2,z.1)) fun h =>
  Cost.bind (Cost.frame recordAll (h.2.2,h.2.1,h.1)) fun q =>
  ret ((q.2.1,q.1),q.2.2)

theorem recordInstall_checked : Checked Bit recordInstall := by
  certify_cost [install_checked,recordAll_checked]

theorem recordInstall_spec (e : D.Grows D' c L) (w : Stored W D) (s : Lists a.toList L)
    (r : Low D T m) (P : Sparse) :
    ∃ W' q u d, recordInstall (((D.dim,a),m),W.data) = (((q,u),W'.data),d) ∧
      q.size = a.size ∧ Lists q.toList L ∧ Low D' T u ∧ Stored W' D' ∧
      (∀ i, D.on i → u.value i = m.value i) ∧
      Web.funds D'.count W' P u ≤ Web.funds D.count W P m + 2*a.size ∧
      d ≤ 115+62*D.tiers+1483*a.size := by
  obtain ⟨q,u,d,y,l,t,v,h,b,f⟩ := install_spec e s r W.back
  obtain ⟨i,x,g⟩ := recordAll_spec e w t P u
  refine ⟨_,_,_,d+(4+269*q.size+0+1)+1,?_,l,t,v,x,h,?_,by omega⟩
  · simp only [recordInstall,Cost.bind,Cost.frame,y,i,ret]
  rw [l] at g
  exact g.trans (Nat.add_le_add_right (Nat.add_le_add_left b _) _)

end GMP.Search.Hub

/-!
# Initialization of paired mark storage
-/

namespace GMP.Search.Hub

open GMP.Cost GMP.Queries.Digit Street Pouch

variable {A : Type} {n i j k t : ℕ} {x : A} {s : Sheet A} {m : Sparse}
  {D D' : System} {L : Links} {a : Edges} {l : List Pair}

variable {B : Sheet ℕ} {g : ℕ → Bool} {v : Array ℕ} {F : Type} {e : F}

variable {guard : Guard F} {c p r : ℕ} {m' : Sparse} {a' : Edges} {v' : Array ℕ}

variable {u : Sparse} {q : Edges} {z : Array ℕ} {p₀ : Pair}

variable {T T' : Links} {i₀ i₁ j₀ j₁ : ℕ}

variable {W : Web} {P P' : Sparse}

def emptyWeb (n : ℕ) : Web := ⟨initial 0 n,initial 0 n⟩
def fresh (n : ℕ) := (Sparse.reserve n).1
def none : Links := fun _ _ => False
abbrev Cabinet := (Sparse × Sparse) × Fiber

def cabinet (W : Web) (P m : Sparse) : Cabinet := ((P,m),W.data)

def boot (n : ℕ) : Run Cabinet :=
  Cost.bind (Sparse.reserve n) fun x =>
  Cost.bind (Sparse.reserve n) fun y =>
  Cost.bind (Pouch.empty (0:ℕ) n) fun a =>
  Cost.bind (Pouch.empty (0:ℕ) n) fun b =>
  ret ((x,y),a,b)

theorem boot_checked : Checked Bit boot := by
  certify_cost [Sparse.reserve_checked (F:=Bit),empty_checked (0:ℕ) .index]

theorem boot_eq (n : ℕ) :
    boot n = (cabinet (emptyWeb n) (fresh n) (fresh n),46) := by
  simp only [boot,Cost.bind,Sparse.reserve_cost,(empty_spec (0:ℕ) n).2,ret]
  rfl

theorem empty_ready (d : Dimensions) :
    Stored (emptyWeb (System.blank d).count) (System.blank d) :=
  ⟨⟨ready_initial ..,ready_initial ..⟩,
    fun _ _ => iff_of_false List.not_mem_nil id,fun _ _ => iff_of_false List.not_mem_nil id⟩

theorem low_empty (d : Dimensions) :
    Low (System.blank d) none (fresh (System.blank d).count) :=
  ⟨rfl,fun _ _ p => p.elim,fun _ p => (p rfl).elim,fun _ _ p => p.elim,fun _ _ p => p.elim⟩

theorem empty_funds (n : ℕ) (P u : Sparse) : Web.funds n (emptyWeb n) P u = 0 := by
  simp [Web.funds,credit,owing,emptyWeb,initial]

end GMP.Search.Hub

