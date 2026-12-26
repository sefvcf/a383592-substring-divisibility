#let title = "Counting integers divisible by every positive substring in a fixed base"
#let repo = "https://github.com/sefvcf/a383592-substring-divisibility"
#let revision = repo + "/tree/dd67631499de0121749c18623dd19d9b9d038d33"
#let oeis = "https://oeis.org/"
#set document(title: title, author: "Duowen Pan", description: "A uniform counting law for all bases, the decimal observation in OEIS A383592, and a Lean 4 formalization.", keywords: ("digit expansions", "divisibility", "integer sequences", "A383592", "Lean 4"), date: none)
#let ink = rgb("#162936")
#let accent = rgb("#105e5a")
#let dim = rgb("#465f70")
#let hair = rgb("#adbfc7")
#let sans(body, size: 9pt, color: dim, weight: "regular") = text(font:"Segoe UI",size:size,fill:color,weight:weight,body)
#let thinrule = line(length: 100%, stroke: .45pt + hair)
#set page(paper:"a4", margin:(top:25mm,bottom:25mm,x:27mm),header-ascent:30%,footer-descent:32%,
  header: context {
    if counter(page).get().first()>1 {
      sans(size:8.55pt)[DUOWEN PAN #h(1fr) DIVISIBILITY BY ALL POSITIVE SUBSTRINGS]
      v(3pt)
      thinrule
    }
  },
  footer: context {
    thinrule
    v(4pt)
    sans(size:8.75pt)[Preprint  ·  26 December 2026 #h(1fr) #link(oeis+"A383592")[OEIS A383592] #h(13pt) #text(weight:"bold",fill:ink)[#counter(page).display("1")]]
  })
#set text(font:"Libertinus Serif", lang:"en",size:11.65pt,fill:ink, kerning:true)
#set par(justify:true, leading:.626em, spacing:1.0em)
#set heading(numbering:"1.")
#show heading.where(level:1): it => block(above:1.12em,below:.72em,sticky:true)[#text(size:16.1pt,fill:ink,weight:"bold")[#text(fill:accent)[#counter(heading).display("1.")]#h(.45em)#it.body]]
#show heading.where(level:2): it => block(above:.86em,below:.64em,sticky:true)[#text(size:12pt,fill:accent,weight:"bold")[#it.body]]
#show link: set text(fill:accent)
#show raw: set text(font:"Consolas",size:9pt)
#show math.equation.where(block:true): set block(above:.82em,below:.82em)
#let lab(x) = text(weight:"bold",fill:accent)[#x]
#let proof = emph[Proof.]
#let endpf = h(1fr) + box(inset:(left:3pt))[$square.stroked$]
#let eq(k, v) = block(width:100%)[#grid(columns:(24pt,1fr,24pt),align:(center+horizon),[],[#align(center,v)],align(right,text(size:10.5pt)[(#k)]))]
#let note(x) = block(above:6pt,below:11pt)[#set par(leading:.46em,justify:false)
#text(size:9.65pt,fill:dim)[#x]]
#let ref(n) = link(label("ref"+str(n)))[#text(fill:accent)[\[#n\]]]
#let citeitem(n,body) = block(above:8.5pt,below:8.5pt,width:100%)[#metadata(n)#label("ref"+str(n))#grid(columns:(22pt,1fr),[#text(fill:accent,weight:"bold")[\[#n\]]],body)]
#let card = math.op("card")
#let ind = $bold(1)$

#let tabl(cols,..items)=block(width:100%,above:9pt,below:9pt)[
  #set text(size:10.6pt)
  #set par(leading:.32em)
  #align(center)[#table(columns:cols,
     stroke:none,
     align:center+horizon,
     inset:(x:6pt,y:4.8pt),
     fill:(x,y)=> if y==0 {rgb("#e8f1f1")} else if calc.even(y){rgb("#f5f7f8")},
     table.hline(stroke:.72pt+accent),..items,table.hline(stroke:.5pt+hair))]
]

#align(center)[
  #sans(size:9.1pt,weight:"bold",color:accent)[NUMBER THEORY #h(6pt) / #h(6pt) DIGITAL EXPANSIONS]
  #v(6pt)
  #text(size:22pt,weight:"bold")[Counting integers divisible by every\ positive substring in a fixed base]
  #v(7pt)
  #text(size:13.1pt)[Duowen Pan #h(.24em) #text(font:"SimSun",size:10.5pt)[潘铎文]]
  #v(1pt)
  #sans(size:9.8pt)[26 December 2026]
]
#v(5pt)
#block(inset:(x:14pt,y:8pt),stroke:(left:1.35pt+accent))[
  #set text(size:10.65pt)
  #set par(leading:.54em)
  #lab[Abstract.] We count the $n$-digit integers divisible by every positive value represented by a contiguous block of their base-$B$ digits. In each base the count eventually increases by a fixed amount every two digits. This amount is a sum of squares of digit class sizes. The key step bounds the length remaining after trailing zeros are removed from any solution with at least three nonzero digits. We give an effective threshold, exact counts for prime powers and bases six and ten, and a proof of Rémy Sigrist's decimal observation in OEIS A383592. The main results are formalized in Lean 4.
]
= The counting problem

Fix an integer $B>=2$. A positive integer $N$ is *admissible* if the value of each positive-valued contiguous block in its standard base-$B$ expansion divides $N$. A leading zero in a block has no effect. For example, the distinct positive blocks of $240$ in base ten have values $2,4,24,40,240$, all divisors of $240$. In contrast, $11$ does not divide $111$. Write $C_B (n)$ for the number of admissible integers in $[B^(n-1),B^n)$, for $n>=1$.

For any positive integer $m$ with $B<=2^m$, put
$ rho_B (a)=a/gcd(a,B^m), quad c_r=card {a:1<=a<B, rho_B (a)=r}, quad K_B=sum_(r=1)^(B-1)c_r^2. $
The quotient removes every prime factor of $a$ that divides $B$. Indeed, every prime exponent in $a<B$ is smaller than $m$. Thus the classes are independent of the choice of $m$.

#lab[Theorem 1.] For every such $B$ and $m$, the full count satisfies
#eq(1, $ C_B (n+2)-C_B (n)=K_B quad "for all" quad n>=m^2+m^3. $)
In particular, $C_B (n)=K_B n/2+O_B (1)$. The stated threshold is sufficient and can be far from optimal.

In 2025 Sigrist #ref(1) recorded that the known decimal terms had only one or two nonzero digits. The binary classification had appeared earlier #ref(2). In base six, however, $(52300000)_6$ has three nonzero digits and is admissible. We show that such exceptions occur in infinitely many bases, yet contribute a constant to each fixed base's count at all sufficiently large lengths.

The suffix observation of Israel #ref(3) supplies one half of the argument. Andrews and Millikan #ref(4) studied trailing zeros under prefix divisibility. Our bound comes from combining a prefix and a suffix that overlap in a single digit. We then count the extensions of each possible core. Sections 5 and 6 specialize the argument to Sigrist's question.

#pagebreak()

= A bound after trailing zeros are removed

Call an admissible integer *exceptional* if it has at least three nonzero digits. Remove all its trailing zeros to obtain its *core* $V$. The following bound uses only two of the divisibility hypotheses. It is useful even for words whose admissibility has yet to be determined.

Let $a,b$ be the first two nonzero digits from the left and $d>=1$ the difference of their positions. If there is a further nonzero digit, write
#eq(2, $ N=V B^t, quad V=P B^k+y, quad P=a B^d+b, quad S=b B^k+y. $)
Here $t>=0$, $k>=1$, $0<y<B^k$, and $B divides.not y$. The $k$ digits representing $y$ may start with zeros and may contain any number of nonzero digits.
#align(center)[#image("figures/blocks.pdf",width:98%,alt:"The prefix through b and the suffix starting at b meet exactly at that digit.")]

#lab[Lemma 2.] If $P divides N$ and $S B^t divides N$ in (2), then $2^d<=b$ and $2^(d+k)<a B^d$. Consequently $d<m$ and the length of $V$ is at most $m^2$.

#proof Since $S divides V$ and $V-S=a B^(d+k)$, write $a B^(d+k)=z S$ with $z>0$. Set $h=a B^d-b z$. Expanding gives $z y=h B^k$, so $0<h<z$. Also, $P divides N$ implies $P divides y B^t$. Multiplication by $z$ gives
#eq(3, $ a B^d=b z+h, quad z y=h B^k, quad 0<h<z, quad P divides h B^(k+t). $)

Write $nu_p (u)$ for the exponent of the prime $p$ in $u$. We use the elementary fact that $B^s divides u v$, $u>0$ and $B divides.not v$ imply $u>=2^s$. For $s>=1$, choose a prime $p divides B$ with $nu_p (v)<nu_p (B)$. Then $nu_p (u)>=(s-1)nu_p (B)+1>=s$. The case $s=0$ is immediate.

Choose the least $i>=0$ with $P divides h B^i$ and write $P w=h B^i$. Since $b h<b z<a B^d<P$, we have
$ 0<b w=(b h)/P B^i <B^i. $ Thus $i>0$, and minimality gives $B divides.not w$. If $i<=d$, then $B^i divides b w$ by subtracting $a B^d w$ from $P w$, a contradiction. Hence $i>d$ and the same subtraction gives $B^d divides b w$.

Apply the elementary fact to $b w$ and $z y$. This yields $2^d<=b$ and $2^k<=z$, whence $2^(d+k)<=b z<a B^d$. Since $b<B<=2^m$, we get $d<m$. Finally $2^(d+k)<B^(d+1)<=2^(m^2)$, so $1+d+k<=m^2$. #endpf

== What the overlap accomplishes

The suffix condition alone allows arbitrarily large $d$. For example, $10^(d+1)+25$ has suffix $25$ dividing it for every $d>=1$. Combining the two conditions in (3) lets us minimize the exponent $i$, regardless of how many trailing zeros $N$ has. This yields the bound on $b$ even for words with more than three nonzero digits.

For instance, $302040500$ gives $a=3$, $b=2$, $d=2$, $k=4$, $y=405$, $t=2$. Here $2^d>b$ already rules out admissibility, regardless of how many zeros are appended.

#pagebreak()

= The proof of the counting law

== When can an integer be extended by zeros?

#lab[Lemma 3.] Let $V>0$ with $B divides.not V$. Then $V B^t$ is admissible if and only if every positive suffix value of $V$ divides $V$ and every positive block value $u$ in $V$ divides $V B^t$.

#proof A block that crosses into the trailing zeros has value $s B^j$ for a suffix value $s$ of $V$ and $1<=j<=t$. Taking $j=t$ gives the suffix condition. Conversely $s divides V$ implies $s B^j divides V B^t$ for every $0<=j<=t$. The blocks inside $V$ give the other condition. For $t=0$ this condition already includes all suffixes. #endpf

The lemma shows that the allowable $t$ for each core form either the empty set or an interval of integers $t>=tau(V)$. For a core from Lemma 2, every positive block value satisfies $u<B^(m^2)<=2^(m^3)$. If $u divides V B^t$ for some $t$, then $u divides V B^(m^3)$. Indeed, primes outside $B$ must already be supplied by $V$, and each prime exponent in $u$ is at most $m^3$. Thus $tau(V)<=m^3$ whenever it exists.

Distinct cores stay distinct after extension to any common length. Every exceptional core that ever contributes therefore gives exactly one admissible integer at each length $n>=m^2+m^3$. This proves stabilization of the exceptional count.

== The contribution of two nonzero digits

An integer with one nonzero digit is always admissible, giving $B-1$ choices per length. With two nonzero digits, the unique form is $N=(a B^d+b) B^t$, where $1<=a,b<B$, $d>=1$ and $t>=0$. Positive blocks have values $a B^i$ for $0<=i<d$, $b B^i$ for $0<=i<=t$, or $(a B^d+b) B^i$ for $0<=i<=t$. Testing the largest exponent in each family gives exactly
#eq(4, $ b divides a B^d quad "and" quad a B^(d-1) divides b B^t. $)
If $t<d-1$, the second condition yields $B divides b$, impossible. Thus $t>=d-1$. Put $e=t+1-d$. Then $n=2d+e$ and the conditions become $b divides a B^d$ and $a divides b B^e$.

Such exponents exist exactly when $rho_B (a)=rho_B (b)$. Necessity follows by comparing valuations at primes outside $B$. For sufficiency take $d=e=m$. For each eligible ordered pair take the least possible $d_0>=1$ and $e_0>=0$ separately. Both are at most $m$. Put $s(a,b)=2d_0+e_0$. Writing $d=d_0+i$, $e=e_0+j$, we obtain a bijection with $i,j>=0$ satisfying $2i+j=n-s(a,b)$.

#lab[Proof of Theorem 1.] A pair contributes zero for $n<s$ and $1+floor((n-s)/2)$ otherwise. Its contribution increases by one from $n$ to $n+2$ whenever $n>=s-2$. There are $sum_r c_r^2$ pairs and $s<=3m$. Since $m^2+m^3>=3m-2$, every pair has this increment throughout the range in (1). The other counts are constant. #endpf

#lab[Corollary 4.] Put $Q_B (x)=sum x^(s(a,b))$ over eligible ordered pairs. Let $E_B (x)=sum x^(ell(V)+tau(V))$ over distinct cores of exceptional integers, where $ell(V)$ is the length of $V$. Both sums are polynomials. The preceding bijections give the formal identity
#eq(5, $ sum_(n>=1) C_B (n) x^n = ((B-1)x+E_B (x))/(1-x) + frac(Q_B (x),(1-x)(1-x^2)). $)

In fact, at the threshold of Theorem 1 and beyond, the one-step increment $C_B (n+1)-C_B (n)$ counts precisely the pairs for which $s(a,b)$ has the parity of $n+1$. The two increments differ in every even base, since $K_B equiv sum_r c_r =B-1$ modulo two.

#pagebreak()

= Prime powers and exceptional bases

#lab[Theorem 5.] Suppose $B=p^r$, where $p$ is prime and $r>=1$. No admissible integer has more than two nonzero digits. At every length $n>=1$ we have
#eq(6, $ 2C_B (n) = (n-1) K_B + (2+ind_(2 divides n))(B-1), quad K_B=((p+1)(B-1))/(p-1)-2r. $)
Here $ind_(2 divides n)$ is one when $n$ is even and zero otherwise.

#proof Suppose there is an exception and use (2) and (3). Since $0<b<p^r$, the valuation $nu_p (b)$ is smaller than $r$ and hence smaller than $nu_p (a B^d)$. Thus $nu_p (P)=nu_p (b)$. From $P divides h B^(k+t)$ it follows that
$ P <= h gcd(P,B^(k+t)) <= h b < a B^d, $
contrary to $P=a B^d+b$. This part of the proof uses only the two blocks from Lemma 2.

For digits in the same class, the larger is the smaller times a power of $p$. As each is less than $B$, the least exponent $d_0$ is always one. Also $e_0=0$ when $a divides b$ and $e_0=1$ otherwise. Write $D$ for the number of eligible ordered pairs satisfying $a divides b$. Each off-diagonal pair and its reversal contribute once to $D$, and all $B-1$ diagonal pairs contribute. Hence $2D=K_B+B-1$.

For these pairs $b=a p^j$ with $0<=j<r$. For a fixed $j$ there are $p^(r-j)-1$ choices for $a$, so
$ D=sum_(j=0)^(r-1)(p^(r-j)-1)=p(B-1)/(p-1)-r. $
This gives the claimed value of $K_B$. The only possible values of $s$ are 2 and 3. Thus the two-step law holds from $n=1$, with $C_B (1)=B-1$ and $C_B (2)=B-1+D$. Iterating on both parities gives (6). #endpf

For example, take $B=8$. The classes are $lr({1,2,4})$, $lr({3,6})$, $lr({5})$ and $lr({7})$, so $K_8=15$ and $D=11$. The first six counts are $7,18,22,33,37,48$. Adding two digits contributes one solution for each of the fifteen eligible pairs.

For a prime base, (6) reduces to $(floor(n/2)+1)(B-1)$ admissible integers. In base two, (4) gives exactly the powers of two and the sums $2^u+2^v$ with $floor(u/2)<=v<u$, recovering Neretin's description #ref(2).

== Infinitely many bases permit three nonzero digits

#lab[Proposition 6.] For each $j>=1$ take $x=16^j-1$, $B=2x$ and $t=4j+1$. In base $B$ the three digits $1,2,x$ followed by $t$ zeros give an admissible integer.

#proof The digit $x$ is a single nonzero digit smaller than $B$. The core is $V=B^2+5x$. Since $5 divides x$, both proper suffix values $x$ and $5x$ divide $V$. The prefix $B+2=2^t$ divides $B^t$ since $B$ is even. The remaining single digits $1$ and $2$ divide $V B^t$. Lemma 3 proves admissibility. The bases increase strictly with $j$. #endpf

The first example has base $30$ and digits $1,2,15$ followed by five zeros. Its core is $975$, and the prefix $32$ divides $975 dot 30^5$ but not $975 dot 30^4$. In general $V$ is odd and $nu_2 (B)=1$, so the prefix $2^t$ forces at least $t$ trailing zeros in this family.

#pagebreak()

= A finite calculation in any given base

The bound in Lemma 2 permits a finite test, but enumerating every word of length $m^2$ is expensive. We describe a smaller search that works with the two parameters $z,h$ in (3). It produces all possible exceptional cores and can also test the strength of the two divisibility conditions in Lemma 2.

== Necessary arithmetic conditions

Take $M=m^2$, $A=a B^d$, $P=A+b$ and $R=P/gcd(P,B^M)$. We have $d<m$ and $z<=b z<A<P<B^(d+1)<=2^M$. Thus all prime powers common to $P$ and arbitrarily high powers of $B$ already occur in $B^M$, and the same holds for $z$. Equation (3) implies
$ R divides h, quad (b+1)h<A, quad z divides h B^M. $
In the middle inequality we used $h<z$. This gives the following procedure, with all divisions in the loops rounded down.

#block(width:100%,fill:rgb("#f0f5f5"),inset:(x:14pt,y:10pt),radius:1.5pt)[
  #set par(leading:.53em)
  #set text(size:10.7pt)
  *For* $1<=a,b<B$ and $1<=d<m$ with $2^d<=b$\
  #h(1em) Set $A=a B^d$, $P=A+b$, $R=P/gcd(P,B^M)$.\
  #h(1em) *For* $1<=j<=floor(A/((b+1)R))$\
  #h(2em) Set $h=j R$ and $z=floor((A-h)/b)$.\
  #h(2em) *Keep* $(a,b,d,z,h)$ if $0<h<z$, $A=b z+h$ and $z divides h B^M$.
]

No possible exception is discarded. The loop includes the endpoint when $(b+1)h=A$. The strict test $h<z$ removes that case.

#tabl((auto,auto,auto,auto),
  [*Base*],[$m$],[*Values of* $j$ *tested*],[*Surviving* $(a,b,d,z,h)$],
  [6],[3],[27],[$(5,2,1,12,6)$],
  [10],[4],[76],[$(3,2,1,12,6)$],
  [12],[4],[148],[none],
)
#note[Table 1. Each total counts the iterations of the inner loop over all eligible $a,b,d$. Lean verifies that every surviving tuple belongs to the indicated list. The loop totals are independent numerical checks.]

== Recovering the digits

For each retained tuple choose the least $k>=0$ for which $z divides h B^k$. It exists by the last test and is positive since $h<z$. Then $y=h B^k/z$ satisfies $0<y<B^k$ and $B divides.not y$ by minimality. A larger $k$ would make $y$ divisible by $B$, so there is at most one core $V=P B^k+y$ per tuple.

For exact enumeration, keep only cores satisfying Lemma 3 for $t=m^3$. For those retained, find the least $t$ between zero and $m^3$ passing the same test. This computes every term of $E_B (x)$ in (5). No bound on the original input length is imposed.

== A worked row of the sieve

For base ten and $(a,b,d)=(3,2,1)$ we have $A=30$, $P=32$ and $R=1$. The loop examines $1<=j<=10$. The equation $30=2z+h$ forces $h$ to be even. Among $h=2,4,6,8$, only $6$ gives $z divides h dot 10^16$, since the other three values give $z=14,13,11$ respectively. With $h=6$ we get $z=12$, $k=1$, $y=5$ and the core $325$. The final check against the original blocks still matters.

#pagebreak()

= Decimal classification and the case of base six

#lab[Theorem 7 (Sigrist's decimal observation).] Every member of OEIS A383592 has one or two nonzero decimal digits. More precisely, the full list consists of
#eq(7, $ a 10^t quad "and" quad (a 10^d +b) 10^t quad "with" quad b divides a 10^d, quad a 10^(d-1) divides b 10^t, $)
where $1<=a,b<=9$, $d>=1$ and $t>=0$. The divisibility conditions apply only to the second family.

#proof An exception must give a row in Table 1. Its only possible tuple is $(3,2,1,12,6)$, forcing $12y=6 dot 10^k$. Since $10 divides.not y$, this requires $k=1$ and $y=5$. But $325 dot 10^t equiv 1$ modulo $3$ for all $t>=0$, so the first digit fails. Formula (4) proves both directions of the remaining classification. Section 7 gives a second, hand-checkable exclusion of exceptions. #endpf

The classes of nonzero decimal digits are $lr({1,2,4,5,8})$, $lr({3,6})$, $lr({7})$ and $lr({9})$. Thus $K_10=5^2+2^2+1+1=31$. The table below groups ordered pairs by the first admissible length $s$. Each entry follows from the two minimum exponents in Section 3. For example, $(a,b)=(5,8)$ gives $d_0=3$, $e_0=1$, hence $s=7$.

#tabl((auto,auto,auto,auto,auto,auto,auto,auto),
[*Base*],[$s=2$],[$s=3$],[$s=4$],[$s=5$],[$s=6$],[$s=7$],[*Total*],
[10],[14],[7],[5],[3],[1],[1],[31],
[6],[8],[5],[3],[1],[0],[0],[17])
#note[Table 2. Coefficients of $Q_B (x)$. The single nonzero digit and exceptional contributions are counted separately.]

The first six decimal counts are $9,23,30,49,59,79$. Since the largest $s$ is seven, the two-step difference is $31$ for $n>=5$. The difference at $n=4$ is $30$, so this threshold is sharp. Iterating from lengths five and six gives
#eq(8, $ 2C_10 (n)=cases(31n-28 &"for even" n, 31n-37 &"for odd" n) quad (n>=5). $)

#lab[Proposition 8.] In base six the admissible integers are the families with one or two nonzero digits in Section 3 together with the exceptions $195 dot 6^t$ for $t>=5$.

#proof Table 1 now gives $12y=6 dot 6^k$, so $k=1$ and $y=3$. The core $(523)_6=195$ has proper suffix values $15,3$, both divisors of $195$. The remaining blocks have values $5,2,32$. Since $195$ is odd, $32 divides 195 dot 6^t$ precisely for $t>=5$, which also suffices for $5$ and $2$. Apply Lemma 3. #endpf

Hence $E_6 (x)=x^8$. The first two counts are $5,13$. For $n>=3$, Table 2 and (5) give
$ 2C_6 (n)=17n-15+5 dot ind_(2 divides n)+2 dot ind_(n>=8). $

== Comparing the counts

#tabl((auto,auto,auto,auto,auto,auto,auto,auto,auto,auto,auto),
  [*Length*],[1],[2],[3],[4],[5],[6],[7],[8],[9],[10],
  [$C_10 (n)$],[9],[23],[30],[49],[59],[79],[90],[110],[121],[141],
  [$C_6 (n)$],[5],[13],[18],[29],[35],[46],[52],[64],[70],[81])
#note[Table 3. In base six the jump from six to eight digits is 18. The first exceptional core contributes the extra unit. At all lengths $n>=8$ the two-step difference is 17.]

#pagebreak()

= A second proof of the decimal observation

Suppose an exceptional decimal integer exists. In (2) we have $P divides N$ and $S 10^t divides N$. Since $10 divides.not y$, take $q in {2,5}$ with $q divides.not y$ and put $p=10/q$. Then $q divides.not S$, so $S divides a p^(d+k)$. Write $L=frac(a p^(d+k),S)$, $U=L q^k$ and $H=a p^d-b U$. Expanding yields
$ L y=H p^k, quad 0<H<U, quad q divides U, quad a p^d=b U+H. $
Remove all factors 2 and 5 from $P$ to leave $R$, and put $g=P/R$. From $P divides y 10^t$ we get $R divides y$. Since $R$ is coprime to $p$ and $L y=H p^k$, we have $R divides H$. In particular
$ (b+1) R <= (b+1) H < b U+H = a p^d. $
Since $H>0$, the strict inequality uses $H<U$. Now $P>a 10^d$ implies $g=P/R>(b+1) q^d>=(b+1) 2^d$.

If $b$ is coprime to ten then $g=1$, impossible. If $b$ is even then $g$ is a power of two. We must have $d<=nu_2 (b)$, since otherwise $nu_2 (P)=nu_2 (b)$ gives $g<=b$. If $b=5$, the same reasoning at five gives $d=1$ and $g$ a power of five. The following table tests whether $P$ is divisible by the least such prime power above $(b+1)2^d$.
#tabl((auto,auto,auto,auto,auto,auto,auto,auto,auto),
  [$(d,b)$],[$(1,2)$],[$(1,4)$],[$(1,5)$],[$(1,6)$],[$(1,8)$],[$(2,4)$],[$(2,8)$],[$(3,8)$],
  [power],[8],[16],[25],[16],[32],[32],[64],[128],
  [$a$],[3, 7],[6],[2, 7],[1, 9],[none],[7],[none],[none])
#note[Table 4. For example, $d=2,b=4$ requires $32 divides 100a+4$. This reduces to $a equiv 7$ modulo eight, so only $a=7$ remains.]

For each surviving $a$, use $p=2,5$ and retain $(b+1)R<a p^d$. In the next table $T=a p^d$. The fourth column lists multiples of $q$ in the open interval $(T/(b+1),T/b)$. The final column requires $R divides T-b U$.
#tabl((auto,auto,auto,auto,auto),
  [$(p,a,b,d)$],[$R$],[$T$],[$U$],[retained $(U,H)$],
  [$(2,3,2,1)$],[1],[6],[none],[none],
  [$(2,6,4,1)$],[1],[12],[none],[none],
  [$(5,2,5,1)$],[1],[10],[none],[none],
  [$(5,3,2,1)$],[1],[15],[6],[$(6,3)$],
  [$(5,6,4,1)$],[1],[30],[none],[none],
  [$(5,7,2,1)$],[9],[35],[12, 14, 16],[none],
  [$(5,7,4,2)$],[11],[175],[36, 38, 40, 42],[none],
  [$(5,7,5,1)$],[3],[35],[6],[none],
  [$(5,9,6,1)$],[3],[45],[none],[none])
#note[Table 5. For $(p,a,b,d)=(5,7,4,2)$, the four values of $H$ are $31,23,15,7$. None is divisible by eleven.]

The sole survivor has $L 2^k=6$, so $k=1$ and $L=3$. Now $L y=H p^k$ gives $y=5$. Again only $325 dot 10^t$ remains, and its first digit does not divide it. At no point was a numerical bound assumed for $k$ or $t$. The first digit condition is essential, since $32$ and $25 dot 10^t$ both divide $325 dot 10^t$ for all $t>=5$.

#pagebreak()

= How many blocks need to be tested?

There is a short criterion for admissibility in several small bases. For a word with at least two nonzero digits, locate its second nonzero digit $b$ from the left. Use the following three blocks, in order.

+ The prefix ending immediately before $b$, with value $a B^(d-1)$.
+ The prefix ending at $b$, with value $P=a B^d+b$.
+ The entire suffix beginning at $b$, including any trailing zeros.

Write $T_B (N)$ for the assertion that all three values divide $N$. For a word with only one nonzero digit, set $T_B (N)$ to true.

#lab[Theorem 9.] For every $2<=B<=13$ and $N>0$, admissibility is equivalent to $T_B (N)$. The least base admitting an inadmissible integer that passes all three tests is $14$.

#proof Necessity follows from the definition. For two nonzero digits the middle test holds automatically, and the other two are exactly (4) after cancellation. Suppose now that all three tests hold and the word has at least three nonzero digits. The second and third tests are precisely the hypotheses of Lemma 2. Thus the exclusions and the sieve above apply without assuming admissibility.

If $B$ is a prime power, the contradiction in Theorem 5 already follows from those two tests. Among the bases below fourteen only $6,10,12$ remain. Table 1 leaves nothing in base twelve. In base ten the sole candidate fails the first test, as in Theorem 7. In base six the second test forces the surviving core to have at least five trailing zeros appended to it. All such integers are admissible by Proposition 8.

In base fourteen let $N=(92370000000)_14=25137 dot 14^7$. Its first two tests use $9$ and $128$, which divide $N$ since $9 divides 25137$ and $128 divides 14^7$. The third uses $441 dot 14^7$, which divides $N$ since $25137=57 dot 441$. The interior block $(23)_14$ has value $31$, but $N$ leaves remainder $17$ on division by $31$. #endpf

== Why each of the three tests appears

Even in base ten no test in this particular list can be omitted. In each row below the two unmarked entries divide $N$. The entry marked with an asterisk does not.

#tabl((auto,auto,auto,auto),
  [*Decimal integer*],[*First prefix*],[*Second prefix*],[*Suffix*],
  [$32 thin 500 thin 000$],[$3^ast$],[$32$],[$2 thin 500 thin 000$],
  [$125$],[$1$],[$12^ast$],[$25$],
  [$13$],[$1$],[$13$],[$3^ast$])
#note[Table 6. The witnesses concern only this fixed choice of blocks. They impose no lower bound on how many operations a different decision procedure might use.]

For example, an enumeration using only the suffix restriction can produce $125$. It is divisible by every positive suffix, including $25$ and $5$, yet it fails the prefix test at $12$. Conversely $3570$ is divisible by all of its prefixes but fails at the suffix $570$.

The test also explains the distinction between enumeration and proof in base ten. Sigrist's PARI program #ref(1) enumerates possible suffix values as divisors of a leading digit times a power of ten, then verifies the blocks. The argument above bounds the possible cores of exceptions before testing them. It applies to every length.

#pagebreak()

= Formal statements and reproducibility

The formalization #ref(5) uses Lean 4.8.0 and its bundled libraries. For a positive integer $N$, define
$ D_(i,j) (N)=floor(N/B^i) mod B^j quad (i,j>=0). $
The arithmetic predicate requires $D_(i,j) (N) divides N$ whenever $D_(i,j) (N)>0$. Skipping past the most significant digit yields zero, and increasing the width past that digit adds only leading zeros. Thus the predicate describes precisely the original blocks. The formalization proves the equivalence with the digit-list formulation as well as existence and uniqueness of standard expansions.

#block(width:100%)[
  #set text(size:10.4pt)
  #set par(leading:.43em)
  #table(columns:(1fr,1.47fr),stroke:none,align:left+horizon,
    inset:(x:6pt,y:6pt),fill:(x,y)=>if y==0 {rgb("#e8f1f1")} else if calc.even(y){rgb("#f5f7f8")},
    table.hline(stroke:.72pt+accent),
    [*Mathematical statement*],[*Selected declarations under* `A383592`],
    [Digit blocks and division],[`Arithmetic.blockIff`, `Arithmetic.literalBlock`],
    [Core bound and stabilization],[`Bounds.coreBound`, `AllBases.extraStep`],
    [Counting actual integers in (1)],[`AllBases.totalSquares`, `Arithmetic.arithmeticStep`],
    [Prime powers and examples],[`total_prime_power`, `Families.unbounded`],
    [Decimal classification and (8)],[`Arithmetic.decimalArithmetic`, `Arithmetic.decimalCount`],
    [Finite sieve and base six],[`Sieve.sound`, `Six.classification`, `Six.countSix`],
    [Three-block criterion],[`TestBoundary.smallBases`, `TestBoundary.leastFailure`],
    table.hline(stroke:.5pt+hair))
]

The counting predicate `Enumeration.hasSize` exhibits a list with no duplicates whose members are exactly the qualifying integers in the indicated interval. Run `python verify.py` to rebuild the four source files in a fresh directory with `--trust=0`. The 66 reported declarations depend only on subsets of `propext`, `Classical.choice` and `Quot.sound`. The two decimal exclusions share the representation lemmas. The generating function, the one-step interpretation and the reconstruction algorithm are mathematical deductions presented here, outside the scope of those formal statements.

Equation (1) is stated directly for integers in `Arithmetic.arithmeticStep`, which uses the intervals $[B^k,B^(k+1))$ and $[B^(k+2),B^(k+3))$ with $n=k+1$. No restriction on digit patterns occurs in either set.

As a separate finite check, `crosscheck.py` reproduced all 10,314 values in Sigrist's table through 37 digits. The proof does not use the table.

#block(above:10pt,below:9pt)[#set text(size:10pt)
#lab[Disclosure.] OpenAI Codex performed the mathematical exploration, proof development, Lean formalization, manuscript drafting and verification runs under the author's direction. This preprint has not been peer reviewed. No priority claim is made.]

== References

#block[
  #set text(size:10.5pt)
  #set par(leading:.4em,justify:false)
  #citeitem(1)[R. Sigrist, #link(oeis+"A383592")[OEIS A383592], 2025. See #link(oeis+"history?seq=A383592&start=10")[revision 6, 2 May 2025], the #link(oeis+"A383592/a383592.gp.txt")[PARI program] and the #link(oeis+"A383592/b383592.txt")[table of terms].]
  #citeitem(2)[L. Quet, #link(oeis+"A175381")[OEIS A175381], 2010. Binary classification by I. Neretin, 24 November 2016.]
  #citeitem(3)[R. Israel, #link("https://mathoverflow.net/a/313100")[answer on divisibility by all suffixes], MathOverflow, 2018. See also #link(oeis+"A178158")[OEIS A178158].]
  #citeitem(4)[T. Andrews, #link("https://math.stackexchange.com/a/3836855")[answer to “The integer sequence A178157”], Mathematics Stack Exchange, 2020, crediting R. Millikan for the trailing-zero bound. See also #link(oeis+"A178157")[OEIS A178157].]
  #citeitem(5)[D. Pan, #link(revision)[Lean proofs and verification scripts], GitHub, 26 December 2026. Commit #link(revision)[`dd67631499de`].]
]
