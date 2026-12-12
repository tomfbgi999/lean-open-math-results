import Classification
import Mathlib.Data.Fintype.Card
namespace OMA.S_mo_104833
open LocalClassification

/-- Disjoint union of two finite simple graphs. -/
def disjointUnion {n m : Nat} (G : SimpleGraph n) (H : SimpleGraph m) : SimpleGraph (n + m) where
  adj u v :=
    (∃ (hu : u.val < n) (hv : v.val < n), G.adj ⟨u.val, hu⟩ ⟨v.val, hv⟩) ∨
    (∃ (hu : n ≤ u.val) (hv : n ≤ v.val),
      H.adj ⟨u.val - n, by omega⟩ ⟨v.val - n, by omega⟩)
  symm _ _ h := by
    rcases h with ⟨hu, hv, hadj⟩ | ⟨hu, hv, hadj⟩
    · exact Or.inl ⟨hv, hu, G.symm _ _ hadj⟩
    · exact Or.inr ⟨hv, hu, H.symm _ _ hadj⟩
  loopless _ h := by
    rcases h with ⟨hu, _, hadj⟩ | ⟨hu, _, hadj⟩
    · exact G.loopless _ hadj
    · exact H.loopless _ hadj

/-- Adding a universal vertex (join with `K_1`) to a finite simple graph. -/
def addUniversal {n : Nat} (G : SimpleGraph n) : SimpleGraph (n + 1) where
  adj u v :=
    (∃ (hu : u.val < n) (hv : v.val < n), G.adj ⟨u.val, hu⟩ ⟨v.val, hv⟩) ∨
    (u.val = n ∧ v.val < n) ∨
    (v.val = n ∧ u.val < n)
  symm _ _ h := by
    rcases h with ⟨hu, hv, hadj⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨hv, hu, G.symm _ _ hadj⟩
    · exact Or.inr (Or.inr ⟨h1, h2⟩)
    · exact Or.inr (Or.inl ⟨h1, h2⟩)
  loopless _ h := by
    rcases h with ⟨hu, _, hadj⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact G.loopless _ hadj
    · omega
    · omega

/-- The friendship graph `F_m` on `2m + 1` vertices: `m` triangles sharing one hub vertex. -/
def friendshipGraph (m : Nat) : SimpleGraph (2 * m + 1) where
  adj u v :=
    (u.val = 2 * m ∧ v.val < 2 * m) ∨
    (v.val = 2 * m ∧ u.val < 2 * m) ∨
    (u.val < 2 * m ∧ v.val < 2 * m ∧
      ((u.val % 2 = 0 ∧ v.val = u.val + 1) ∨ (v.val % 2 = 0 ∧ u.val = v.val + 1)))
  symm _ _ h := by omega
  loopless _ h := by omega

/-- A graph is a split graph if its vertices partition into a clique and an independent set. -/
def IsSplit {n : Nat} (G : SimpleGraph n) : Prop :=
  ∃ inClique : Fin n → Prop,
    (∀ u v, u ≠ v → inClique u → inClique v → G.adj u v) ∧
    (∀ u v, ¬ inClique u → ¬ inClique v → ¬ G.adj u v)


namespace Extra
variable {n m k : Nat} {G : SimpleGraph n} {H : SimpleGraph m} {K : SimpleGraph k}

theorem trans (e : HasInduced G H) (d : HasInduced H K) : HasInduced G K := by
  obtain ⟨f,i,a⟩ := e
  obtain ⟨g,j,b⟩ := d
  exact ⟨fun x => f (g x),fun _ _ h => j _ _ (i _ _ h),fun _ _ => (a _ _).trans (b _ _)⟩

theorem self (G : SimpleGraph n) : HasInduced G G :=
  ⟨id,fun _ _ e => e,fun _ _ => Iff.rfl⟩

inductive Bad : {k : Nat} → SimpleGraph k → Prop where
  | p : Bad (pathGraph 6)
  | c : Bad (cycleGraph 5)
  | a (k : Nat) (h : k ≥ 6) : Bad (antiholeGraph k)

theorem avoid : IsMO104833 G ↔ ∀ {j} (J : SimpleGraph j), Bad J → ¬ HasInduced G J := by
  rw [prCharacterization]
  constructor
  · rintro ⟨p,c,a⟩ _ J b
    cases b with
    | p => exact p
    | c => exact c
    | a _ h => exact a _ h
  · intro h
    exact ⟨h _ .p,h _ .c,fun k hk => h _ (.a k hk)⟩

theorem hereditary (s : IsMO104833 G) (e : HasInduced G H) : IsMO104833 H :=
  avoid.mpr fun _ b d => avoid.mp s _ b (trans e d)

theorem constSide (b : Bad K) (S : Fin k → Prop)
    (E : ∀ x y, K.adj x y → (S x ↔ S y)) : (∀ i, S i) ∨ (∀ i, ¬S i) := by
  suffices h : ∃ z, ∀ i, S i ↔ S z by
    obtain ⟨z,t⟩ := h
    by_cases a : S z
    · exact .inl fun i => (t i).mpr a
    exact .inr fun i e => a ((t i).mp e)
  have chain (hk : 0 < k) (e : ∀ x y : Fin k, x.val+1=y.val → K.adj x y) :
      ∃ z, ∀ i, S i ↔ S z := by
    refine ⟨⟨0,hk⟩,?_⟩
    rintro ⟨i,hi⟩
    induction i with
    | zero => exact Iff.rfl
    | succ i ih =>
      exact (E _ ⟨i,by omega⟩ (K.symm _ _ (e _ _ rfl))).trans (ih (by omega))
  cases b with
  | p => exact chain (by decide) fun _ _ h => .inl h
  | c => exact chain (by decide) fun _ _ h => ⟨by decide,.inl h⟩
  | a k hk =>
    refine ⟨⟨0,by omega⟩,?_⟩
    intro i
    by_cases h : i.val = 0
    · have eq : i = (⟨0,by omega⟩ : Fin k) := Fin.ext h
      rw [eq]
    by_cases t : i.val = 1
    · apply Iff.trans (b:=S ⟨3,by omega⟩) <;> apply E <;>
        simp only [antiholeGraph,complGraph,cycleGraph,Fin.ext_iff,ne_eq] <;> omega
    by_cases u : i.val+1=k
    · apply Iff.trans (b:=S ⟨2,by omega⟩) <;> apply E <;>
        simp only [antiholeGraph,complGraph,cycleGraph,Fin.ext_iff,ne_eq] <;> omega
    apply E
    simp only [antiholeGraph,complGraph,cycleGraph,Fin.ext_iff,ne_eq]
    omega

theorem union (s : IsMO104833 G) (t : IsMO104833 H) : IsMO104833 (disjointUnion G H) := by
  apply avoid.mpr
  rintro k K b ⟨f,i,e⟩
  have side := constSide b (fun x => (f x).val < n) (by
    intro x y a
    rcases (e x y).mpr a with ⟨_,_,_⟩ | ⟨_,_,_⟩ <;> omega)
  rcases side with l|r
  · apply avoid.mp s K b
    refine ⟨fun x => ⟨(f x).val,l x⟩,fun x y h => i x y (Fin.ext (congrArg (@Fin.val n) h)),?_⟩
    intro x y
    rw [← e]
    constructor
    · exact fun h => .inl ⟨l x,l y,h⟩
    · rintro (⟨_,_,a⟩ | ⟨v,_,_⟩)
      · exact a
      · exact False.elim (Nat.not_le.mpr (l x) v)
  · have rr (x) := Nat.le_of_not_gt (r x)
    apply avoid.mp t K b
    refine ⟨fun x => ⟨(f x).val-n,by have := rr x; omega⟩,?_,?_⟩
    · intro x y h
      have := rr x
      have := rr y
      have he : (f x).val-n = (f y).val-n := congrArg (@Fin.val m) h
      apply i
      omega
    intro x y
    rw [← e]
    constructor
    · exact fun h => .inr ⟨rr x,rr y,h⟩
    · rintro (⟨v,_,_⟩ | ⟨_,_,a⟩)
      · exact False.elim (r x v)
      · exact a


theorem missing (b : Bad K) : ∀ x, ∃ y, x ≠ y ∧ ¬ K.adj x y := by
  cases b with
  | p => simp only [pathGraph]; decide
  | c => simp only [cycleGraph]; decide
  | a k hk =>
    intro x
    by_cases h : x.val+1 < k
    · exact ⟨⟨x.val+1,h⟩,by simp only [ne_eq,Fin.ext_iff]; omega,fun e => e.2 ⟨by omega,.inl rfl⟩⟩
    exact ⟨⟨0,by omega⟩,by simp only [ne_eq,Fin.ext_iff]; omega,
      fun e => e.2 ⟨by omega,.inr (.inr (.inr ⟨rfl,by omega⟩))⟩⟩

theorem apex (s : IsMO104833 G) : IsMO104833 (addUniversal G) := by
  apply avoid.mpr
  rintro k K b ⟨f,i,e⟩
  have l (x) : (f x).val < n := by
    obtain ⟨y,d,a⟩ := missing b x
    have ne : f x ≠ f y := fun p => d (i x y p)
    apply Classical.byContradiction
    intro hh
    exact a ((e x y).mp (.inr (.inl ⟨by omega,by omega⟩)))
  apply avoid.mp s K b
  refine ⟨fun x => ⟨(f x).val,l x⟩,fun x y h => i x y (Fin.ext (congrArg (@Fin.val n) h)),?_⟩
  intro x y
  rw [←e]
  constructor
  · exact fun h => .inl ⟨l x,l y,h⟩
  · have := l x
    have := l y
    rintro (⟨_,_,a⟩ | ⟨_,_⟩ | ⟨_,_⟩)
    · exact a
    · omega
    · omega

theorem p4 (b : Bad K) : HasInduced K (pathGraph 4) := by
  cases b with
  | p =>
    refine ⟨fun i => ⟨i.val,by omega⟩,fun i j h => Fin.ext (congrArg (@Fin.val 6) h),fun _ _ => Iff.rfl⟩
  | c =>
    refine ⟨fun i => ⟨i.val,by omega⟩,fun i j h => Fin.ext (congrArg (@Fin.val 5) h),?_⟩
    simp only [cycleGraph,pathGraph]
    decide
  | a k hk =>
    let f : Fin 4 → Fin 4 := fun i => ⟨(3*i.val+2)%5, by
      have a : ∀ j : Fin 4, (3*j.val+2)%5 < 4 := by decide
      exact a i⟩
    have inj : ∀ i j, f i = f j → i=j := by decide
    have edges : ∀ i j, (f i ≠ f j ∧ ¬ (pathGraph 4).adj (f i) (f j)) ↔
        (pathGraph 4).adj i j := by simp only [pathGraph]; decide
    refine ⟨fun i => ⟨(f i).val,by omega⟩,
      fun i j h => inj i j (Fin.ext (congrArg (@Fin.val k) h)),?_⟩
    intro i j
    rw [←edges]
    simp only [antiholeGraph,complGraph,cycleGraph,pathGraph,ne_eq,Fin.ext_iff]
    omega

theorem cograph (p : ¬ HasInduced G (pathGraph 4)) : IsMO104833 G :=
  avoid.mpr fun _ b h => p (trans h (p4 b))

theorem friendship (m : Nat) : IsMO104833 (friendshipGraph m) := by
  apply cograph
  rintro ⟨f,i,e⟩
  have a := (e 0 1).mpr (Or.inl rfl)
  have b := (e 1 2).mpr (Or.inl rfl)
  have c : ¬ (friendshipGraph m).adj (f 1) (f 3) := fun h =>
    (show ¬ (pathGraph 4).adj 1 3 by simp only [pathGraph]; decide) ((e 1 3).mp h)
  have d : f 1 ≠ f 3 := fun h => (by decide : (1 : Fin 4) ≠ 3) (i _ _ h)
  have q : f 0 ≠ f 2 := fun h => (by decide : (0 : Fin 4) ≠ 2) (i _ _ h)
  have z : ¬ (friendshipGraph m).adj (f 0) (f 2) := fun h =>
    (show ¬ (pathGraph 4).adj 0 2 by simp only [pathGraph]; decide) ((e 0 2).mp h)
  simp only [friendshipGraph] at a b c z
  omega


theorem splitInduced (s : IsSplit G) (d : HasInduced G K) : IsSplit K := by
  obtain ⟨C,c,l⟩ := s
  obtain ⟨f,i,e⟩ := d
  exact ⟨fun x => C (f x), fun x y h a b =>
    (e x y).mp (c _ _ (fun eq => h (i _ _ eq)) a b),
    fun x y a b t => l _ _ a b ((e _ _).mpr t)⟩

theorem splitDual (s : IsSplit (complGraph G)) : IsSplit G := by
  obtain ⟨C,c,l⟩ := s
  refine ⟨fun x => ¬ C x,?_,?_⟩
  · intro x y h a b
    exact Classical.byContradiction fun t => l x y a b ⟨h,t⟩
  intro x y a b e
  exact (c x y (fun h => G.loopless _ (by rwa [←h] at e))
    (Classical.byContradiction a) (Classical.byContradiction b)).2 e

theorem pair (a b c d : Fin n) (ab : G.adj a b) (cd : G.adj c d)
    (cross : ∀ x y, (x=a ∨ x=b) → (y=c ∨ y=d) → x≠y ∧ ¬G.adj x y) : ¬ IsSplit G := by
  rintro ⟨C,q,r⟩
  have pick (x y) (h : G.adj x y) : ∃ u, (u=x ∨ u=y) ∧ C u := by
    by_cases p : C x
    · exact ⟨x,.inl rfl,p⟩
    exact ⟨y,.inr rfl,Classical.byContradiction fun t => r x y p t h⟩
  obtain ⟨x,hx,s⟩ := pick a b ab
  obtain ⟨y,hy,t⟩ := pick c d cd
  exact (cross x y hx hy).2 (q x y (cross x y hx hy).1 s t)

theorem fiveNotSplit : ¬ IsSplit (cycleGraph 5) := by
  rintro ⟨C,q,r⟩
  have edge (x y) (h : (cycleGraph 5).adj x y) : ¬C x → C y :=
    fun a => Classical.byContradiction fun b => r x y a b h
  have gap (x y) (h : x≠y ∧ ¬ (cycleGraph 5).adj x y) : C x → ¬C y :=
    fun a b => h.2 (q x y h.1 a b)
  have z : ¬C 0 := by
    intro c
    exact r 2 3 (gap 0 2 (by simp only [cycleGraph]; decide) c)
      (gap 0 3 (by simp only [cycleGraph]; decide) c) ⟨by decide,.inl rfl⟩
  exact gap 1 4 (by simp only [cycleGraph]; decide)
    (edge 0 1 ⟨by decide,.inl rfl⟩ z) (edge 0 4 (by simp only [cycleGraph]; decide) z)

theorem split (s : IsSplit G) : IsMO104833 G := by
  apply avoid.mpr
  intro k K b e
  have t := splitInduced s e
  cases b with
  | p =>
    apply pair (G:=pathGraph 6) 0 1 3 4 (.inl rfl) (.inl rfl) _ t
    simp only [pathGraph]
    decide
  | c => exact fiveNotSplit t
  | a k hk =>
    apply pair (G:=cycleGraph k) ⟨0,by omega⟩ ⟨1,by omega⟩ ⟨3,by omega⟩ ⟨4,by omega⟩
      ⟨by omega,.inl rfl⟩ ⟨by omega,.inl rfl⟩ _ (splitDual t)
    intro x y
    simp only [cycleGraph,ne_eq,Fin.ext_iff]
    omega


def Low (G : SimpleGraph n) : Prop := ∀ x a b c, G.adj x a → G.adj x b → G.adj x c →
  a=b ∨ a=c ∨ b=c

def Two (G : SimpleGraph n) : Prop := ∀ x, ∃ a b, a≠b ∧ G.adj x a ∧ G.adj x b

theorem lowCycle (n : Nat) : Low (cycleGraph n) := by
  intro x a b c
  simp only [cycleGraph,Fin.ext_iff]
  omega

theorem lowPath (n : Nat) : Low (pathGraph n) := by
  intro x a b c
  simp only [pathGraph,Fin.ext_iff]
  omega

theorem twoCycle (h : n ≥ 3) : Two (cycleGraph n) := by
  intro x
  by_cases t : x.val=0
  · refine ⟨⟨1,by omega⟩,⟨n-1,by omega⟩,?_⟩
    simp only [cycleGraph,ne_eq,Fin.ext_iff]
    omega
  by_cases u : x.val+1=n
  · refine ⟨⟨0,by omega⟩,⟨n-2,by omega⟩,?_⟩
    simp only [cycleGraph,ne_eq,Fin.ext_iff]
    simp only [true_and]
    omega
  refine ⟨⟨x.val-1,by omega⟩,⟨x.val+1,by omega⟩,?_⟩
  simp only [cycleGraph,ne_eq,Fin.ext_iff]
  simp only [true_or, and_true]
  omega

theorem notTwo : ¬ Two (pathGraph 6) := by
  intro h
  obtain ⟨a,b,d,e,f⟩ := h 0
  simp only [pathGraph,Fin.val_zero] at e f
  omega

theorem lowInd (l : Low G) (e : HasInduced G H) : Low H := by
  obtain ⟨f,i,g⟩ := e
  intro x a b c u v w
  rcases l _ _ _ _ ((g _ _).mpr u) ((g _ _).mpr v) ((g _ _).mpr w) with h|h|h
  · exact .inl (i _ _ h)
  · exact .inr (.inl (i _ _ h))
  · exact .inr (.inr (i _ _ h))

theorem lowAnti (l : Low G) (h : k ≥ 6) : ¬ HasInduced G (antiholeGraph k) := by
  intro e
  have d := lowInd l e ⟨0,by omega⟩ ⟨2,by omega⟩ ⟨3,by omega⟩ ⟨4,by omega⟩
  simp only [antiholeGraph,complGraph,cycleGraph,ne_eq,Fin.ext_iff] at d
  omega

theorem ontoCycle (l : Low G) (u : ∀ i j : Fin n, i.val+1=j.val → G.adj i j)
    (h : k ≥ 3) (f : Fin k → Fin n) (i : ∀ x y, f x=f y → x=y)
    (g : ∀ x y, G.adj (f x) (f y) ↔ (cycleGraph k).adj x y) : Function.Surjective f := by
  let P (x) := ∃ j, f j=x
  have closed (x y) (a : G.adj x y) : P x → P y := by
    rintro ⟨j,rfl⟩
    obtain ⟨v,w,d,b,c⟩ := twoCycle h j
    rcases l _ _ _ _ ((g _ _).mpr b) ((g _ _).mpr c) a with e|e|e
    · exact False.elim (d (i _ _ e))
    · exact ⟨v,e⟩
    · exact ⟨w,e⟩
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) (f ⟨0,by omega⟩).isLt
  have eq : ∀ x, P x ↔ P ⟨0,hn⟩ := by
    rintro ⟨x,hx⟩
    induction x with
    | zero => exact Iff.rfl
    | succ x ih =>
      have a := u ⟨x,by omega⟩ ⟨x+1,hx⟩ rfl
      exact Iff.trans ⟨closed _ _ (G.symm _ _ a), closed _ _ a⟩ (ih (by omega))
  let z : Fin k := ⟨0,by omega⟩
  exact fun x => (eq x).mpr ((eq (f z)).mp ⟨z,rfl⟩)

theorem cycleEq (hn : n ≥ 3) (hk : k ≥ 3) (e : HasInduced (cycleGraph n) (cycleGraph k)) :
    n=k := by
  obtain ⟨f,i,g⟩ := e
  have s := ontoCycle (lowCycle n) (fun _ _ q => ⟨hn,.inl q⟩) hk f i g
  have a := Fintype.card_le_of_surjective f s
  have b := Fintype.card_le_of_injective f (fun _ _ => i _ _)
  simp only [Fintype.card_fin] at a b
  omega

theorem noPathCycle (h : k ≥ 3) : ¬ HasInduced (pathGraph 6) (cycleGraph k) := by
  rintro ⟨f,i,g⟩
  have s := ontoCycle (lowPath 6) (fun _ _ q => .inl q) h f i g
  apply notTwo
  intro x
  obtain ⟨j,rfl⟩ := s x
  obtain ⟨a,b,d,p,q⟩ := twoCycle h j
  exact ⟨f a,f b,fun t => d (i _ _ t),(g _ _).mpr p,(g _ _).mpr q⟩

theorem six : ¬ HasInduced (cycleGraph 6) (pathGraph 6) := by
  rintro ⟨f,i,g⟩
  have s : Function.Surjective f := Classical.byContradiction fun h =>
    Nat.lt_irrefl _ (Fintype.card_lt_of_injective_not_surjective f (fun _ _ => i _ _) h)
  apply notTwo
  intro x
  obtain ⟨a,b,d,p,q⟩ := twoCycle (n:=6) (by decide) (f x)
  obtain ⟨v,rfl⟩ := s a
  obtain ⟨w,rfl⟩ := s b
  exact ⟨v,w,fun t => d (congrArg f t),(g _ _).mp p,(g _ _).mp q⟩


theorem dual (e : HasInduced (complGraph G) H) : HasInduced G (complGraph H) := by
  obtain ⟨f,i,g⟩ := e
  refine ⟨f,i,?_⟩
  intro x y
  change G.adj (f x) (f y) ↔ (x≠y ∧ ¬H.adj x y)
  rw [←g]
  constructor
  · intro a
    exact ⟨fun h => G.loopless _ (by rwa [←h] at a),fun h => h.2 a⟩
  · rintro ⟨d,t⟩
    exact Classical.byContradiction fun a => t ⟨fun h => d (i _ _ h),a⟩

theorem twice (G : SimpleGraph n) : complGraph (complGraph G) = G := by
  have e : (complGraph (complGraph G)).adj = G.adj := by
    funext x y
    apply propext
    constructor
    · rintro ⟨d,t⟩
      exact Classical.byContradiction fun a => t ⟨d,a⟩
    · intro a
      exact ⟨fun h => G.loopless _ (by rwa [←h] at a),fun h => h.2 a⟩
  cases G
  exact SimpleGraph.mk.injEq _ _ _ _ _ _ |>.mpr e

theorem antiEq (hn : n≥3) (hk : k≥3) (e : HasInduced (antiholeGraph n) (antiholeGraph k)) :
    n=k := by
  have a := dual e
  unfold antiholeGraph at a
  rw [twice] at a
  exact cycleEq hn hk a

theorem noBig (h : m > n) : ¬ HasInduced G H := by
  rintro ⟨f,i,_⟩
  have t := Fintype.card_le_of_injective f (fun _ _ => i _ _)
  simp only [Fintype.card_fin] at t
  omega

theorem antiPath (n : Nat) : ¬ HasInduced (antiholeGraph n) (pathGraph 6) := by
  intro e
  have l := lowInd (lowCycle n) (dual e)
  simp only [Low,complGraph,pathGraph] at l
  exact (by decide : ¬ (∀ x a b c : Fin 6,
    (x ≠ a ∧ ¬ (x.val+1=a.val ∨ a.val+1=x.val)) →
    (x ≠ b ∧ ¬ (x.val+1=b.val ∨ b.val+1=x.val)) →
    (x ≠ c ∧ ¬ (x.val+1=c.val ∨ c.val+1=x.val)) →
    a=b ∨ a=c ∨ b=c)) l

theorem five : HasInduced (antiholeGraph 5) (cycleGraph 5) := by
  let p : Fin 5 → Fin 5 := fun i => ⟨(i.val*2)%5,by omega⟩
  refine ⟨p,by decide,?_⟩
  simp only [antiholeGraph,complGraph,cycleGraph]
  decide

theorem pathAnti (k : Nat) (h : k ≥ 5) : ¬ HasInduced (pathGraph 6) (antiholeGraph k) := by
  by_cases t : k=5
  · subst k
    exact fun e => noPathCycle (by decide) (trans e five)
  exact lowAnti (lowPath 6) (by omega)

theorem antiBerge (hn : n≥6) (even : n%2=0) : IsBerge (antiholeGraph n) := by
  intro k h odd
  constructor
  · intro e
    have a := dual e
    by_cases t : k=5
    · subst k
      have z := cycleEq (by omega) (by decide) (trans a five)
      omega
    exact lowAnti (lowCycle n) (by omega) a
  intro e
  have := antiEq (by omega) (by omega) e
  omega

theorem boundary (hn : n≥4) (ne : n≠5) (p : ¬HasInduced (cycleGraph n) (pathGraph 6)) :
    IsMO104833 (cycleGraph n) := by
  refine (prCharacterization _).mpr ⟨p,?_,fun _ h => lowAnti (lowCycle n) h⟩
  exact fun e => ne (cycleEq (by omega) (by decide) e)

theorem outside (b : Bad K) : ¬ IsMO104833 K := fun e => avoid.mp e _ b (self K)

end Extra

open Extra

theorem main :
    (∀ {n : Nat} (G : SimpleGraph n),
      IsMO104833 G ↔
        ¬ HasInduced G (pathGraph 6) ∧
        ¬ HasInduced G (cycleGraph 5) ∧
        (∀ k, k ≥ 6 → ¬ HasInduced G (antiholeGraph k))) ∧
    (∀ {n m : Nat} (G : SimpleGraph n) (H : SimpleGraph m),
      IsMO104833 G → HasInduced G H → IsMO104833 H) ∧
    (∀ {n m : Nat} (G : SimpleGraph n) (H : SimpleGraph m),
      IsMO104833 G → IsMO104833 H → IsMO104833 (disjointUnion G H)) ∧
    (∀ {n : Nat} (G : SimpleGraph n),
      IsMO104833 G → IsMO104833 (addUniversal G)) ∧
    (∀ m : Nat, IsMO104833 (friendshipGraph m)) ∧
    (∀ {n : Nat} (G : SimpleGraph n), ¬ HasInduced G (pathGraph 4) → IsMO104833 G) ∧
    (∀ {n : Nat} (G : SimpleGraph n), IsSplit G → IsMO104833 G) ∧
    (IsMO104833 (cycleGraph 4) ∧ IsMO104833 (cycleGraph 6)) ∧
    ((IsBerge (pathGraph 6) ∧ (∀ k, k ≥ 5 → ¬ HasInduced (pathGraph 6) (antiholeGraph k)) ∧
        ¬ IsMO104833 (pathGraph 6)) ∧
     (¬ HasInduced (cycleGraph 5) (pathGraph 6) ∧
        (∀ k, k ≥ 6 → ¬ HasInduced (cycleGraph 5) (antiholeGraph k)) ∧
        ¬ IsMO104833 (cycleGraph 5)) ∧
     (IsBerge (antiholeGraph 6) ∧ ¬ HasInduced (antiholeGraph 6) (pathGraph 6) ∧
        ¬ IsMO104833 (antiholeGraph 6)) ∧
     (IsBerge (antiholeGraph 8) ∧ ¬ HasInduced (antiholeGraph 8) (pathGraph 6) ∧
        ¬ HasInduced (antiholeGraph 8) (antiholeGraph 6) ∧
        ¬ IsMO104833 (antiholeGraph 8))) := by
  refine ⟨prCharacterization,fun _ _ => hereditary,fun _ _ => union,fun _ => apex,
    friendship,fun _ => cograph,fun _ => split,?_,?_⟩
  · exact ⟨boundary (by decide) (by decide) (noBig (by decide)),
      boundary (by decide) (by decide) six⟩
  exact ⟨⟨fun k h _ => ⟨noPathCycle (by omega),pathAnti k h⟩,pathAnti,outside .p⟩,
    ⟨noBig (by decide),fun _ h => noBig (by omega),outside .c⟩,
    ⟨antiBerge (by decide) (by decide),antiPath 6,outside (.a 6 (by decide))⟩,
    ⟨antiBerge (by decide) (by decide),antiPath 8,
      fun e => (by decide : 8 ≠ 6) (antiEq (by decide) (by decide) e),
      outside (.a 8 (by decide))⟩⟩

end OMA.S_mo_104833
#print axioms OMA.S_mo_104833.main
