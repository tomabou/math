import LDMI.Scale

/-! Certified composition. The degree and the coefficient are indices
of a certificate, never inputs to the interpreter. A let-binding shares
the computed value by reference. Bounds also cover constant-size tags. -/
namespace LDMI.Prog
variable {K W Γ A B C I : Type} [Field K] [DecidableEq K] [Field W] [LinearOrder W]
  {m : Scale K W} {a b d i j k : ℕ}
  {f : Γ → A} {g : Γ → B} {h : A → B}

def fit (p : Prog m a i f) (D C : ℕ) (hd : a ≤ D := by decide) (hc : i ≤ C := by decide) :
    Prog m D C f :=
  ⟨p.code,p.work.trans (m.mono hd hc),p.memory.trans (m.mono (by omega) hc),
    p.nodes.trans hc,p.short,p.form,p.control_eq⟩

def congr (p : Prog m a i f) {f' : Γ → A} (eq : ∀ x, f x = f' x) : Prog m a i f' :=
  let e := funext eq
  let r := (e ▸ p : Prog m a i f')
  ⟨r.code,r.work,r.memory,r.nodes,r.short,p.form,by
    have h : ∀ (q : Γ → A) (t : f = q), (t ▸ p : Prog m a i q).code.control = p.form := by
      intro q t
      cases t
      exact p.control_eq
    exact h f' e⟩

def prim (m : Scale K W) (e : Atom (arithmetic K W) f) : Prog m 0 3 f :=
  ⟨.atom e,by simp [Code.bound,Scale.cap],by simp [Code.space,Scale.cap],by simp [Code.nodes],trivial,e.control,rfl⟩

def arg (m : Scale K W) (A : Type) : Prog m 0 3 (fun x : A => x) := prim m .skip

def pair (p : Prog m a i f) (q : Prog m b j g) :
    Prog m (max a b) (i+j+2) (fun x => (f x,g x)) :=
  ⟨.pair p.code q.code,m.pay p.work q.work (le_max_left ..) (le_max_right ..) _,
    m.pay p.memory q.memory (by omega) (by omega) _,
    Nat.add_le_add (Nat.add_le_add p.nodes q.nodes) (by decide),⟨p.short,q.short⟩,
    .pair p.form q.form,by rw [Code.control,p.control_eq,q.control_eq]⟩

def seq (p : Prog m a i f) (q : Prog m b j h) :
    Prog m (max a b) (i+j+2) (fun x => h (f x)) :=
  ⟨.seq p.code q.code,by
    rw [Code.bound]
    exact le_trans (Nat.add_le_add_left (by decide : 1 ≤ 2) _)
      (m.pay p.work q.work (le_max_left ..) (le_max_right ..) 2),
    m.pay p.memory q.memory (by omega) (by omega) _,
    Nat.add_le_add (Nat.add_le_add p.nodes q.nodes) (by decide),⟨p.short,q.short⟩,
    .seq p.form q.form,by rw [Code.control,p.control_eq,q.control_eq]⟩

def act (p : Prog m a i f) (e : Atom (arithmetic K W) h) :
    Prog m a (i+5) (fun x => h (f x)) :=
  (p.seq (prim m e)).fit _ _ (by omega) le_rfl

def fst {f : Γ → A × B} (p : Prog m a i f) : Prog m a (i+5) (fun x => (f x).1) :=
  p.act .pairL
def snd {f : Γ → A × B} (p : Prog m a i f) : Prog m a (i+5) (fun x => (f x).2) :=
  p.act .pairR

/-- Lift an expression through one more binding. -/
def up (p : Prog m a i f) (B : Type) :
    Prog m a (3+i+2) (fun x : Γ × B => f x.1) :=
  ((prim m .pairL).seq p).fit _ _ (by omega) le_rfl

def put (p : Prog m a i f) {g : Γ × A → B} (q : Prog m b j g) :
    Prog m (max a b) (3+i+2+j+2) (fun x => g (x,f x)) :=
  (((arg m Γ).pair p).seq q).fit _ _ (by omega) le_rfl

def cond {t : Γ → Bool} {f g : Γ → A} (c : Prog m a i t) (p : Prog m b j f) (q : Prog m d k g) :
    Prog m (max a (max b d)) (i+j+k+3) (fun x => if t x then f x else g x) :=
  ⟨.cond c.code p.code q.code,by
    rw [Code.bound]
    have := m.choose c.work p.work q.work (d := max a (max b d)) (by omega) (by omega) (by omega) 3
    omega,
    m.choose c.memory p.memory q.memory (by omega) (by omega) (by omega) _,
    Nat.add_le_add (Nat.add_le_add (Nat.add_le_add c.nodes p.nodes) q.nodes) (by decide),
    ⟨c.short,p.short,q.short⟩,.cond c.form p.form q.form,
    by rw [Code.control,c.control_eq,p.control_eq,q.control_eq]⟩

def casesOpt {t : Γ → Option A} {f : Γ → B} {g : Γ × A → B}
    (c : Prog m a i t) (p : Prog m b j f) (q : Prog m d k g) :
    Prog m (max a (max b d)) (i+j+k+3) (fun x => (t x).elim (f x) (fun y => g (x,y))) :=
  ⟨.casesOpt c.code p.code q.code,by
    rw [Code.bound]
    have := m.choose c.work p.work q.work (d := max a (max b d)) (by omega) (by omega) (by omega) 3
    omega,
    m.choose c.memory p.memory q.memory (by omega) (by omega) (by omega) _,
    Nat.add_le_add (Nat.add_le_add (Nat.add_le_add c.nodes p.nodes) q.nodes) (by decide),
    ⟨c.short,p.short,q.short⟩,.casesOpt c.form p.form q.form,
    by rw [Code.control,c.control_eq,p.control_eq,q.control_eq]⟩

def casesSum {t : Γ → A ⊕ B} {f : Γ × A → C} {g : Γ × B → C}
    (c : Prog m a i t) (p : Prog m b j f) (q : Prog m d k g) :
    Prog m (max a (max b d)) (i+j+k+3)
      (fun x => (t x).elim (fun y => f (x,y)) (fun z => g (x,z))) :=
  ⟨.casesSum c.code p.code q.code,by
    rw [Code.bound]
    have := m.choose c.work p.work q.work (d := max a (max b d)) (by omega) (by omega) (by omega) 3
    omega,
    m.choose c.memory p.memory q.memory (by omega) (by omega) (by omega) _,
    Nat.add_le_add (Nat.add_le_add (Nat.add_le_add c.nodes p.nodes) q.nodes) (by decide),
    ⟨c.short,p.short,q.short⟩,.casesSum c.form p.form q.form,
    by rw [Code.control,c.control_eq,p.control_eq,q.control_eq]⟩

def tab {f : Γ × I → A} (p : Prog m a i f) (v : Range m I) (ha : a < 3 := by decide) :
    Prog m (a+1) (i+4+2) (fun x l => f (x,l)) := by
  refine ⟨.tab v.axis v.limit p.code,?_,?_,?_,⟨rfl,v.small,p.short⟩,
    .tab v.axis.segments v.extent.expr p.form,by rw [Code.control,p.control_eq]; rfl⟩
  · rw [Code.bound]
    have h := Nat.add_le_add (m.setup (a:=a+1) (by omega)) (m.repeat_bound p.work v.small 4)
    simpa only [Scale.cap,Nat.add_mul,Nat.add_comm] using h
  · rw [Code.space,show min 3 (a+1) = a+1 by omega]
    have mem := p.memory
    rw [show min 3 a = a by omega] at mem
    have h := Nat.add_le_add (m.const (a+1) 3) (m.repeat_bound mem v.small 1)
    apply le_trans h
    rw [← add_mul_cap]
    exact m.mono le_rfl (by omega)
  · rw [Code.nodes]; have := p.nodes; omega
where
  add_mul_cap {K W : Type} (m : Scale K W) (a i j : ℕ) :
      m.cap a (i+j) = m.cap a i + m.cap a j := Nat.add_mul _ _ _

def scan (p : Prog m a i f) {g : Γ × A × I → A} (q : Prog m b j g)
    (v : Range m I) (s : SpaceOf m A d k)
    (hs : d ≤ min 3 (max a (b+1)) := by decide) :
    Prog m (max a (b+1)) (i+j+5+2*k)
      (fun x => v.axis.indices.foldl (fun y l => g (x,y,l)) (f x)) := by
  refine ⟨.scan v.axis v.limit s.layout p.code q.code,?_,?_,?_,⟨rfl,v.small,p.short,q.short⟩,
    .scan v.axis.segments v.extent.expr p.form q.form,by rw [Code.control,p.control_eq,q.control_eq]; rfl⟩
  · rw [Code.bound]
    let D := max a (b+1)
    have z := p.work.trans (m.mono (le_max_left a (b+1)) le_rfl)
    have init := m.setup (a:=D) (by unfold D; omega)
    have body := (m.repeat_bound q.work v.small 3).trans (m.mono (le_max_right a (b+1)) le_rfl)
    apply le_trans _ (m.mono (le_refl D) (show i+2+(j+3) ≤ i+j+5+2*k by omega))
    simpa only [Scale.cap,Nat.add_mul] using Nat.add_le_add (Nat.add_le_add z init) body
  · rw [Code.space]
    let e := min 3 (max a (b+1))
    have h := m.pay p.memory q.memory (d := e) (by unfold e; omega) (by unfold e; omega) 5
    have r := Nat.mul_le_mul_left 2 (s.ok.trans (m.mono hs le_rfl))
    change _ ≤ m.cap e _
    rw [Scale.cap,Nat.add_mul,Nat.mul_assoc]
    unfold Scale.cap at h r
    unfold e at h ⊢
    omega
  · rw [Code.nodes]; have := p.nodes; have := q.nodes; omega

end LDMI.Prog
