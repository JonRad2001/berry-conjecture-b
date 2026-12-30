# Die Größe des ersten Vorteils bei wachsender Beobachtungszahl

Mathematische Ausarbeitung von OpenAI Codex für Jonathan Radeck, 30.12.2026. **Papierbeweis auf Grundlage des linearen Satzes.** Die verwendeten Resultate aus [Linear](Linear.md), [Leiter](Leiter.md) und [Konvergenz](Konvergenz.md) sind unten einzeln angegeben. Diese Arbeit ist keine maschinelle Prüfung dieser Grundlagen. Sie benutzt keine der neuen Vermutungen zu $L$-Funktionen und kein Ergebnis aus dem neuen OpenAI-Mathematikkatalog.

## 1. Ergebnis

Beide unabhängigen Bernoulli-Arme haben anfänglich dasselbe **feste** Mittel $0<p<1$ und positive Beta-Parameter. Die Konzentrationen sind $s<t$. Wir schreiben $n+1$ für die Zahl aller noch verfügbaren Züge, $\sigma=\sqrt{p(1-p)}$, $\tau=t-s$, $G_n$ für den optimalen Erwartungswert mit erster Wahl des ersten Arms abzüglich des entsprechenden Wertes mit erster Wahl des zweiten.

Für die folgenden Konstanten verwenden wir **unabhängige** Versuche vom Mittel $p$. Ihr zentrierter und durch $\sigma$ geteilter Summenweg sei $S_j$, beginnend bei $S_0=0$. Setze

$$
 \begin{split}
 T_- &=\inf\{j\ge1:S_j\le0\},\qquad T_+=\inf\{j\ge1:S_j>0\},\\
 H_- &=-S_{T_-},\qquad H_+=S_{T_+},\qquad
 \ell_\pm=\mathbb E H_\pm,\\
 h_j&=\Pr(S_1\ge0,\ldots,S_j\ge0,\ S_j=0),\qquad h_0=1,\\
 W&=\sum_{j\ge0} h_j,\qquad
 D_p(\tau)=\frac{1}{W}\sum_{0\le j<\tau}(1-j/\tau)h_j .
 \end{split}
$$

Für unabhängige Kopien von $H_-$ schreibe $L_m$ für ihre Summe bis $m$, mit $L_0=0$, unabhängig von $H_+$. Die Funktion aus Leiter (10) ist für $z\ge0$

$$
 C_p(z)=\frac{\ell_-}{\ell_+}
    \sum_{m\ge0}\mathbb E\min\{H_+,(z-L_m)_+\}.
$$

**Satz.** Für jede Folge mit $n\longrightarrow\infty$ und $(n+\tau)/t\longrightarrow0$ gilt, ohne untere Schranke an $\tau>0$,

$$
 \boxed{\quad
 G_n=\frac{\sigma}{t}\,
       C_p\!\left(\sqrt{\frac{2n}{\pi}}\frac{\tau}{t}\right)
              D_p(\tau)\,(1+o(1)).
 \quad}                                                               \tag{1}
$$

Die Aussage betrifft einen relativen Fehler. Es gibt keine Annahme über das Verhältnis von $n$ zu $\tau$. Auch ein gegen null gehender Konzentrationsunterschied ist zulässig. Keine Gleichmäßigkeit für variierendes $p$ wird behauptet.

Für irrationales $p$ ist $D_p=1$. Für rationales $p$ ist $h_j$ nur an Vielfachen des Nenners möglich. Für $p=1/2$ ist $C_p(z)=z$, $W=2$ und $h_{2j}=\binom{2j}{j}/(4^j(j+1))$. Damit ist der asymptotische Vorfaktor für $0<\tau\le2$ genau halb so groß wie für $\tau\to\infty$. Für $\tau=3$ ist $D_{1/2}(3)=13/24$. Im Allgemeinen ist $\tau D_p(\tau)$ stückweise linear. Die rechtsseitige Steigung springt an jedem $j>0$ mit $h_j>0$ um $h_j/W$.

[Rishi Popawala, Schritt 25](https://github.com/Rishi0507/berry-bandit-conjecture-1972/tree/aa2359eb77098d6e927df427e6f201503f664d49) behandelt den Grenzübergang bei **fester** Zahl der Züge. Er identifiziert die Rolle der ersten Rückkehr auf oder unter null und weist ausdrücklich auf eine Sonderrolle der Masseabstände jenseits des Nenners hin. Hier werden die wachsende Zugzahl und diese Abstufungen gemeinsam behandelt. Die Abstufungen entstehen sogar dann, wenn die Verschiebung der Entscheidungsgrenze in standardisierten Einheiten verschwindet.

## 2. Voraussetzungen aus der linearen Rechnung

Wir benutzen die Notation aus Linear mit $L=t$, $u=(n+\tau)/L$. Die dortige Zusatzbedingung $\tau\le n$ war für den reinen Vorzeichensatz eine erlaubte Reduktion. Für die verwendeten Zwischenschritte reicht das hier vergrößerte $u=o(1)$ aus. Wir gehen die Änderungen durch.

* In Linear §§2 bis 4 ist $|S/L-1|+|T/L-1|+H/L\le 4u$ für große $n$, mit $S=s+i,\ T=t+j,\ H=n-i-j+1$. Die Grenze $c(i,j)=\sqrt H(T-S)b(S/L,T/L,H/L)/L$ ist $O(u\sqrt H)$ und ihre Änderung einschließlich des Faktors $r_A$ ist $O(u/\sqrt H)$. Die dortigen Schichtbereiche und die Übergangsschranke $2/L$ bleiben gültig. Die deterministischen Neigungen, der Wechsel der Wahrscheinlichkeiten und alle Summenabschätzungen benutzen nur diese Schranken und $n/L\le u$. Für die ersten und letzten Viertel wird die verlangte Kleinheit von $u$ schließlich erreicht.
* In Linear §§5 bis 7 bleiben die Abschätzungen der glatten Funktionen und der Schrittweiten mit demselben Ersatz gültig. In §6.3 gilt $|U|+|V|\le C(n+1)$ ab jedem Vergleichsstart mit beschränktem $Z$, weil die anfängliche Differenz $O(1+u\sqrt{n+1})$ beträgt. In §7 ist das tatsächlich benötigte $K$ für eine feste Toleranz fest. Insbesondere gelten Linear (2) für **jede** hinreichend kleine feste Toleranz $\rho>0$ schließlich und Linear (4) für die echten Gewichte bei beschränktem Anfangsabstand. Linear §8.1 gibt dieselbe Geschwisterschranke $C/L$. Das negative und positive Endargument von Linear §8.2 muss nicht auf $\tau>n$ ausgedehnt werden.
* Bei einem Vergleichsstart mit beliebigem fest beschränktem $Z$ und verbleibender Zugzahl $N+1$ gilt
$$
       D_{\rm Start}-A_{0,\rm Start}=o(1)
                         \quad(N\to\infty,\ u\to0).                  \tag{2}
$$
Hier ist $D_{\rm Start}=LG_N/\sigma(p_{A,\rm Start})$, $A_0$ die ungemittelte Funktion in Linear (22). Tatsächlich gilt Linear (28) mit einer vom festen Bereich abhängigen Konstante. Nur die Vorzeichen der **Kinder** gehen in die Sekantengewichte ein, dafür reicht das bereits bewiesene Linear (2). In Linear §3 ist jeder feste Anfangsbereich zugelassen. Man nimmt nach Sicherung der Vorzeichen $K$ beliebig groß, dann $u$ beliebig klein und $N\ge2K$. Für alle $N\ge0$ bleibt die Differenz im festen Bereich beschränkt, für die endlich vielen kleinen $N$ durch die Rekursion.
* Für gleiches Mittel an einzelnen Achsenstellen benutzen wir das eindeutige Vorzeichen bei verschiedenen Massen und noch wenigstens zwei Zügen aus Linear (1). Dafür ist kein vergrößertes $u$ im **Satz** von Linear erforderlich. Die jeweils größere Masse ist asymptotisch $L$, die verbleibende Zugzahl höchstens $n+1$.

Im Weiteren gelten $x_0=s/L,\ y_0=1,\ w_0=(n+1)/L$ und
$$
 c_n=c(0,0)=\sqrt{n+1}\frac{\tau}{L}b(x_0,y_0,w_0)
       \sim \lambda_n:=\sqrt{2n/\pi}\,\tau/L,
$$
da $b(1,1,0)=\sqrt{2/\pi}$ nach Konvergenz. Wir betrachten nacheinander Folgen mit Grenzwert von $\lambda_n$ in $(0,\infty]$ und mit Grenzwert null.

## 3. Abstände von mindestens konstanter Größe

Für $\lambda_n\to\lambda\in(0,\infty)$ gilt $D_{\rm Start}=C_p(\lambda)+o(1)$ nach (2) und Linear (23) im Zentrum. Tatsächlich gehen $\alpha,\beta,C_*,b_J$ dort gegen eins und $Q_{\alpha,\beta}(z)\to C_p(z)$ lokal gleichmäßig nach Leiter (3). Wegen $\tau\to\infty$ ist $D_p(\tau)\to1$, wie auch in §4 aus der Summierbarkeit folgt.

Für $\lambda_n\to\infty$ zeigen wir $D_{\rm Start}\sim c_n$. Wir halten hier und bis zum ersten Eintritt in einen festen Bereich die Einheit $L/\sigma(p)$ fest. Wähle die Grenze $D_4$ dieses Bereichs so groß, dass bei $Z>D_4$ alle Kinder sowohl für den wahren Wert als auch für alle verschobenen Tests positive Vorzeichen haben und die Außenrechnung von Linear §6 gilt. Dies ist möglich wegen der beschränkten Schritte und Linear (2). Bis zum ersten $Z\le D_4$ oder zum Blatt wird also nur auf dem ersten Arm gemittelt. Vergleiche mit dem **gemittelten** Test $\bar A$. Beim Eintritt ist die Differenz beschränkt. Für den wahren Wert folgt dies aus (2) nach lokaler Normierung, mit beschränktem Quotienten der Einheiten. Für den Test folgt es direkt aus Linear (22). Am Blatt ist der Fehler nach Linear (25) beschränkt.

Vor dem Stopp kostet der laufende Fehler im Erwartungswert insgesamt $O(1)$. Für die Außenrechnung in Linear §§6.2 bis 6.3 reichen $|p_e-p|=O(u)$ und $r_A\asymp1$, die ab dem ursprünglichen Start überall gelten. Bei einem durchgehend gezogenen ersten Arm ist
$$
   \mathbb E e^{-c' Z_{k,0}^2/H}
         \le C\min(1,\sqrt H/\sqrt{k+1}),\qquad H=n-k+1 .
$$
Dazu genügt Linear §§3.2 und 3.4 ohne Überlebensforderung. Im unabhängigen mittleren Viertel beträgt die Intervallwahrscheinlichkeit höchstens $C(1+|I|)/\sqrt{k+1}$, der Wechsel zum echten Maß ist nach der dortigen Einteilung summierbar. Der Ableitungsbetrag von $Z$ nach der ersten Höhe liegt zwischen $1/2$ und $2$, unabhängig von der Größe des Anfangsabstands. Zerlegen in Intervalle der Länge $\sqrt H$ genügt. Die nichtnegativen Fehlerschranken vor dem Stopp sind durch die entsprechenden ungestoppten Erwartungen beschränkt. Die äußeren Terme in Linear (26) lassen sich nun genau wie am Ende von §7 dort summieren.

Am Start ist $\bar A=c_n(1+O(u))+O(1)$ nach Linear (22), da $F_0$ an $z=0$ verschwindet und Steigung $1+O(u)$ besitzt. Das zeigt $D_{\rm Start}\sim c_n$. Nach Linear (20) und der gleichmäßig beschränkten Differenz zwischen $K(z)$ und dessen Verschiebungsmittel ist $C_p(\lambda_n)=\lambda_n+O(1)$. Auch in diesem Fall folgt (1).

## 4. Die beiden unabhängigen Überlebensfaktoren

Von nun an sei $\lambda_n\to0$. Zur Wahl eines Parameters für die spätere Ableitung schreiben wir $d=t-s'$ mit $0<d\le\tau$ und variieren $s'$ anstelle von $s$. Für zunächst unabhängige Versuche vom Mittel $p$ setze

$$
 \begin{split}
 \mathcal A_a(d)&=\{S_i\ge0\ (1\le i\le a),\
                         S_i>0\ (d\le i\le a,\ i\ge1)\},\\
 \mathcal B_b&=\{S_j>0\ (1\le j\le b)\},\\
 U_a(d)&=\mathbb E[S_a\,;\mathcal A_a(d)],\qquad
 V_b=\Pr(\mathcal B_b),\qquad W(d)=\sum_{0\le j<d}h_j .
 \end{split}
$$

Beide Ereignisse werden jeweils an dem dafür vorgesehenen Stapel gelesen. Wir zeigen

$$
 \begin{aligned}
  &0<\ell_\pm,\quad 2\ell_+\ell_-=1,\quad
          W=1/\Pr(H_->0)<\infty,\\
  &U_a(d)=\ell_-W(d)+o(1)\quad(a\to\infty),\\
  &V_b\le C/\sqrt{b+1},\qquad
            \sum_{b=0}^n V_b\sim 2\sqrt{2/\pi}\,\ell_-\sqrt n .
 \end{aligned}                                                       \tag{3}
$$

Die erste Zeile folgt aus Leiter (5) bis (9) und der Beobachtung, dass ein Weg mit nichtnegativen Teilsummen, der bei null endet, die Verkettung beliebig vieler vollständiger erster Rückkehrstücke mit Höhe $H_-=0$ ist. Für das Produkt der Mittel wendet man Leiter (5) auf $z^2$ bei $z=0$ an und lässt $r\uparrow1$. Beide Höhen sind beschränkt. Es bleibt $-1=-2\ell_+\ell_-$.

Für $M_a=\mathbb E[S_a\,;T_->a]$ liefert Stoppen bei $T_-\wedge a$ genau $M_a=\mathbb E[H_-\,;T_-\le a]\to\ell_-$. Nach der letzten Nullstelle der zulässigen ersten Folge gilt
$$
                  U_a(d)=\sum_{j\le a,\ j<d} h_j M_{a-j}.
$$
Summierbarkeit der $h_j$ und Beschränktheit der $M_j$ zeigen die zweite Zeile von (3) **gleichmäßig** in $d>0$.

Die Schranke für $V_b$ ist Leiter (8). Für $k_\pm(r)=\mathbb E r^{T_\pm}$ gibt die Spaltung aus Leiter (5)
$$
 \sum_{b\ge0}V_b r^b=\frac{1-k_-(r)}{1-r}
       =(1-r)^{-1/2}\left(\frac{1-k_-(r)}{1-k_+(r)}\right)^{1/2}.
$$
Der Wurzelfaktor hat absolut summierbare Taylor-Koeffizienten. Denn sein Logarithmus hat nach Leiter (6) und (7) Koeffizienten $O(j^{-3/2})$, und die Exponentialreihe konvergiert in der Summennorm. Der Wert bei eins ist $\sqrt{\ell_-/\ell_+}=\sqrt2\,\ell_-$. Die Partialsummen der Koeffizienten von $(1-r)^{-1/2}$ sind asymptotisch $2\sqrt{n/\pi}$ nach Stirling. Falten und dominierte Konvergenz geben die letzte Formel in (3).

Aus der Reihe für $C_p$ folgt außerdem
$$
 C_p'(0+)=\frac{\ell_-}{\ell_+}\sum_{m\ge0}\Pr(L_m=0)
                    =2\ell_-^2 W .                                 \tag{4}
$$
Hier ist $H_+>0$ fast sicher, und für $0<z\le1$ wird der Differenzenquotient des Summanden durch $\mathbf1_{\{L_m\le1\}}$ dominiert. Diese Wahrscheinlichkeiten fallen exponentiell, da jeder absteigende Schritt eine feste Chance auf eine feste positive Höhe hat.

## 5. Späte Rückkehr an die Entscheidungsgrenze

Wir begründen, warum unabhängig von der Länge der Beobachtungszeit nach einem langen festen Anfangsstück die gegenseitigen Einflüsse der beiden Stapel vernachlässigt werden können. Dazu brauchen wir eine Wahrscheinlichkeit mit genau einer Potenz $m^{-1/2}$ und einem **verschwindenden** Vorfaktor.

Sei $m\in[\varepsilon n,n]$ mit festem $\varepsilon>0$, $S_l$ wie oben unter dem unabhängigen Maß, $A,D$ fest positiv und $u\to0$. Definiere
$$
       W_l^*=S_l+A u\left(\frac{l}{\sqrt m}
                            +\sum_{i=1}^l(m-i+1)^{-1/2}\right).
$$
Verlange das Ereignis $\mathcal E$ aus Linear §3.1 für $W^*$ mit festen Konstanten. Nach dem ersten strikten Unterschreiten von $-D_1$ hat also jede weitere strikte Abnahme des laufenden Minimums Größe höchstens $\eta_0$, wobei $0<\eta_0$ kleiner als die halbe Größe des möglichen negativen Schritts ist. Die folgende Aussage gilt auch für das in Linear (7) verwendete $W^+$, wenn seine nichtnegativen Zusatzschritte **einzeln** durch die hier angeschriebenen nach oben beschränkt sind und deterministisch vorliegen. Wir arbeiten direkt mit der jeweils verwendeten Folge.

Dann gilt für $J\to\infty$ nach $n\to\infty$
$$
 \lim_{J\to\infty}\limsup_{n\to\infty}\ \sup_m
 \sqrt m\,\Pr\left(\mathcal E,\
       \exists l\in[J,m]: S_l\le D+A u l/\sqrt m\right)=0.            \tag{5}
$$
In (5) dürfen die Konstanten der Schwelle und der Zusatzschritte auch verschieden sein.

**Beweis.** Bis zu jeder festen Fraktion $1-\gamma$ der Länge sind die angefügten Schritte höchstens $C_\gamma u/\sqrt m$. Wir benutzen zwei Folgen der Stoppabschätzung Linear §3.3, hier unter dem unabhängigen Maß ohne Kippung. Bis zu einem Zeitpunkt $v\le(1-\gamma)m$ hat $\mathcal E$ Wahrscheinlichkeit höchstens $C_\gamma/\sqrt{v+1}$. Es bezeichne $Q_l$ die Zahl der weiteren strikten Abnahmen nach dem ersten Unterschreiten von $-D_1$ bis $l$, im Fall ohne Unterschreiten null. Nach einer Stoppzeit $l\le(1-\gamma)m$ mit augenblicklicher Höhe $w$ kostet die fortgesetzte Forderung bis $l+\lfloor\gamma m/2\rfloor$ bedingt auf die Vorgeschichte höchstens
$$
            C_\gamma(1+w_++Q_l)/\sqrt m .                            \tag{6}
$$
Vor dem ersten Unterschreiten von $-D_1$ beträgt der erste Abstand höchstens $D_1+w_+$. Wurde schon unterschritten, ist der Abstand zum bisherigen Minimum höchstens $C(1+w_++Q_l)$ wegen beschränkten ersten Überschreitens. Für die Wahrscheinlichkeit ab der Stoppzeit benutzt man dann Linear (9) bis (10) und die Zerlegung in Rekordabschnitte, mit diesem Anfangsabstand. Wir können eine Abnahme am Ende des ersten Abschnitts freilassen und alle späteren kleinen Abnahmen mit einem geometrischen Faktor belasten. Das liefert (6). Ebenso ist
$$
 \mathbb E\big[(1+Q_v)\,;\mathcal E\text{ bis }v\big]
                                     \le C_\gamma/\sqrt{v+1} .        \tag{7}
$$
Die Begründung aus Linear §3.3 gilt unverändert mit einem zusätzlichen Faktor $1+q$ bei genau $q$ Abnahmen. Für eine Stoppzeit $l\ge v$ berücksichtigen wir auf $\mathcal E$ bis $l$ auch die nach $v$ hinzugekommenen Abnahmen. Bedingt auf den Stand bei $v$ haben diese bis $l$ eine summierbare obere Schwanzschranke $(1-c)^{(q-1)_+}$ für mindestens $q$ weitere kleine Abnahmen, denn nach einer ersten beliebigen neuen Rekordzeit ist jeder nächste Abwärtsschritt mit fester Wahrscheinlichkeit zu groß. Die Stoppzeit kann dabei höchstens Abnahmen weglassen. Insbesondere gilt für jede so gewählte, bis $(1-\gamma)m$ befristete Stoppzeit $l\ge v$ mit der Möglichkeit des Nichteintritts
$$
 \mathbb E[1+Q_l\,;l\text{ eingetreten, }\mathcal E\text{ bis }l]
                            \le C_\gamma/\sqrt{v+1}.
$$

Für $J\le l\le(1-\gamma)m$ zerlege nach dyadischen Abschnitten $v\le l<2v$, beginnend mit $v=J$. Stoppe im jeweiligen Abschnitt bei der ersten Rückkehr unter die in (5) genannte Schwelle. Dann gilt $w_+\le C_\gamma(1+u v/\sqrt m)$. Benutze (7) bis $v$ und (6) danach. Die Kosten nach Multiplikation mit $\sqrt m$ summieren sich zu höchstens
$$
                C_\gamma\sum_v(v^{-1/2}+u\sqrt{v/m})
                    \le C_\gamma'(J^{-1/2}+u).
$$

Für das letzte Stück der Länge $\lceil\gamma m\rceil$, $0<\gamma<1/4$, fordere zunächst nur $\mathcal E$ bis zur Zeit $\lfloor m/4\rfloor$, mit Kosten $C/\sqrt m$. Die Wahrscheinlichkeit, dass im letzten Stück die Summe vom dortigen Start aus um mehr als $\gamma^{1/4}\sqrt m$ abweicht, ist höchstens $C\sqrt\gamma$ nach der Maximalungleichung für zentrierte unabhängige Summen. Andernfalls liegt bei der behaupteten Rückkehr der Wert $S_{\lfloor(1-\gamma)m\rfloor}$ unter $D+(Au+\gamma^{1/4})\sqrt m$. Er liegt auf $\mathcal E$ auch über $-C(\log(m+2)+u\sqrt m)$, bis auf Wahrscheinlichkeit $O(m^{-3})$ nach der geometrischen Schranke für die Zahl der weiteren Abnahmen. Das unveränderte mittlere Viertel liefert daher bedingt auf das erste Viertel die obere Wahrscheinlichkeit $C(\gamma^{1/4}+u+\log(m+2)/\sqrt m)$. Dies beweist (5) durch nacheinander erfolgende Grenzübergänge in $n,J$ und $\gamma$.

Die Forderung $S_i\ge0$ für alle $i$ impliziert $\mathcal E$. Somit gilt (5) auch mit dieser strengeren Forderung.

## 6. Vom aktiven Blatt zum Produkt zweier Ereignisse

Schreibe $X_i,Y_j$ für die zentrierten, durch $\sigma$ geteilten Summen auf den zwei Stapeln. Unter dem echten Maß $\Pr_{\rm B}$ sind die beiden Stapel unabhängig, aber die Ergebnisse eines Stapels sind nach der Beta-Mischung abhängig. Unter $\Pr_0$ liegen zwei unabhängige Folgen unabhängiger Versuche mit Parameter $p$ vor.

An einem offenen Intervall mit festen Entscheidungen für die Variable $s'=t-d$ verwenden wir die binären Gewichte aus Linear (29). Bei Lücke null wählen wir $\pi=0$ einheitlich. Es genügt, nichtganzzahlige $d$ zu betrachten. Für $a+b=n$ und $a,b\ge\varepsilon n$ zeigen wir
$$
       \mathbb E_{\rm B}[w_{ab} X_a]
                     = U_a(d)V_b+o(n^{-1/2})                         \tag{8}
$$
gleichmäßig in diesem Bereich und in $0<d\le\tau$.

**Wechsel zum unabhängigen Maß.** Die Beiträge mit $R_a$ oder $R_b$ aus Linear §3.1 größer als eine feste Zahl $M$ sind nach Linear §§3.2 bis 3.4 im Betrag höchstens $C e^{-c M^2}/\sqrt{b+1}$. Das gilt für die Gewichte unter beiden Maßen. Es gilt auch für $\mathbf1_{\mathcal A_a(d)}\mathbf1_{\mathcal B_b}$, weil auf beiden Stapeln alle Summen nichtnegativ sind und somit die Vorwärtsbedingungen aus Linear gelten. Im übrigen Bereich ist das Verhältnis der echten und der unabhängigen Wortwahrscheinlichkeiten $1+o_M(1)$ gleichmäßig. Für die obere Schranke genügt Linear §3.2. Für die untere beachte man, dass der Quotient für einen Stapel der Länge $m$ und der Masse $S$ mit $k$ Erfolgen von $k$ zum nächsten $k+1$ um den Faktor
$$
                   \frac{(Sp+k)(1-p)}{(S(1-p)+m-1-k)p}
$$
verändert wird. Sein Minimum liegt daher bei einem $k$ mit $|k-mp|\le1$. Dort ist sein Logarithmus $O(m/S)$. Tatsächlich gilt mit $f(x)=\log(1+x)$
$$
 \log\frac{\Pr_{\rm B}(\text{Wort})}{\Pr_0(\text{Wort})}
  =\sum_{j<k} f(j/(Sp))
   +\sum_{j<m-k} f(j/(S(1-p)))-\sum_{j<m} f(j/S),
$$
mit Summen ab null. Der Ersatz jeder Summe durch das entsprechende Integral kostet höchstens den letzten Funktionswert am rechten Rand. Verschiebt man im ersten und zweiten Integral die obere Zählgrenze auf $mp$ bzw. $m(1-p)$, kostet das jeweils $O((m+1)/S)$. Die drei verbleibenden Integrale heben sich nach Skalierung auf. Das Minimum ist somit $1+o(1)$. Der Wechsel kostet in (8) nach den erwähnten Erwartungsschranken nur $o_M(n^{-1/2})$ zuzüglich der genannten Ränder.

**Frühe und späte Tests.** Auf jedem Gewicht eins gibt es einen Weg von $(0,0)$ zum Punkt, der immer den durch $\pi$ ausgewählten Vorgänger benutzt. Jeder Schritt auf dem ersten Stapel benötigt am erreichten Punkt $G>0$, auf dem zweiten $G\le0$. Für beide Stapel sind die Vorwärtsbedingungen aus Linear §3.1 notwendig. Bei gegebenen $R_a,R_b\le M$ genügen für die dortigen Neigungen die Schranken aus §5 oben, mit festem $A$ je Klasse. Die Klassen werden bei der Wahrscheinlichkeitsabschätzung vereinigt. Im Folgenden müssen die Toleranzen für die Vorzeichen beliebig klein wählbar sein. Für die notwendigen Vorwärtsbedingungen verwenden wir nur eine einzige feste kleine Toleranz aus Linear, so dass ihre Konstanten für alle weiteren Tests dieselben bleiben.

Wir dürfen auf den beiden in (8) verglichenen Ereignissen, abgesehen von einem Fehler $o(n^{-1/2})$ im dortigen iterierten Grenzübergang, für sämtliche $l\ge J$ bis zum jeweiligen Ende verlangen
$$
          X_l>D+C u l/\sqrt n,\qquad
          Y_l>D+C u l/\sqrt n                                      \tag{9}
$$
mit hinreichend großen festen $D,C$. Denn (5) kostet auf dem betreffenden Stapel $o(n^{-1/2})$ in Wahrscheinlichkeit, und die nötige Vorwärtsbedingung auf dem anderen kostet $O(n^{-1/2})$. Bei festen Klassen sind die Bedingungen getrennt. Es gilt $|X_a|\le M\sqrt{a+1}$. Die Reihenfolge ist erst $n\to\infty$, dann $J\to\infty$, zuletzt $M\to\infty$.

Zum Vorzeichentest verwenden wir bei $i+j\le n$
$$
 Z_{ij}=\frac{L}{s'+i} X_i-\frac{L}{t+j}Y_j+
                  r_A c(i,j),\qquad
 |r_A c(i,j)|\le C'\left(\lambda_n+u(i+j)/\sqrt n\right).           \tag{10}
$$
Alle Faktoren vor $X_i,Y_j$ gehen gleichmäßig gegen eins, und $r_A$ bleibt zwischen festen positiven Konstanten. Die letzte Abschätzung folgt aus $T-S=d+j-i$ und $d\le\tau$. Für festes $J$ trennt ein fester positiver Abstand sämtliche von null verschiedenen möglichen Werte von $X_i,Y_j$ mit $i,j<J$ von null. Bei Bedarf verkleinern wir für den Vorzeichentest die Toleranz in Linear (2) abhängig von diesem festen $J$ und verwenden $n$ hinreichend groß.

Auf $\mathcal A_a(d)\cap\mathcal B_b$ und unter (9) haben alle Punkte beider Achsen bis $(a,0)$ und $(0,b)$ die für Gewicht eins benötigten strikten Vorzeichen. Für die späten Punkte genügt (10) mit (9), für die frühen positiven Höhen die feste Trennung. Bei einer frühen Null des ersten Stapels ist $i<d$, also $s'+i<t$. Bei gleichen Mitteln liefert der strikte Teil des linearen Satzes das positive Vorzeichen. Alle betrachteten Achsenstellen liegen vor dem Blatt. Beide Achsen erhalten Gewicht eins, damit erhält auch das ganze Rechteck Gewicht eins, unabhängig von den inneren Entscheidungen.

Umgekehrt betrachte einen ausgewählten Weg zu einem aktiven Blatt mit (9) und auf diesem Weg die erste Verletzung der beiden Bedingungen $\mathcal A,\mathcal B$. Sie muss einen frühen Index des betreffenden Stapels haben. Bei Verletzung auf dem ersten Stapel ist $X_i\le0$, während die bisherige zweite Höhe $Y_j\ge0$ ist. Ist $j\ge J$, erzwingen (9), (10) das falsche Vorzeichen für einen ersten Schritt, da dann $i<J\le j$. Bei $j<J$ erzwingt jede strikte Ungleichung dasselbe. Sind beide Höhen null, muss $j=0$ sein, da auf dem zweiten Stapel positive Indizes zuvor strikte Positivität verlangten. Dann ist $i>d$, und Linear liefert bei gleichen Mitteln ein negatives Vorzeichen. Bei Verletzung auf dem zweiten Stapel ist $Y_j\le0,\ X_i\ge0$. Die gleichen strikten Tests schließen alle Fälle aus, außer wenn beide null sind. In diesem Fall ist $i=0$ oder $i<d$, also $s'+i<t+j$. Das Vorzeichen ist strikt positiv, ebenfalls unmöglich. Die beiden Fälle mit frühen Nullhöhen betreffen nur Punkte mit $i+j<2J<n$.

Das beweist die behauptete Ersetzung der aktiven Menge unter (9). Unter dem unabhängigen Maß gibt die Produktform genau $U_a(d)V_b$. Zusammen mit den Fehlerabschätzungen beweist dies (8).

## 7. Ableitung und Integration

Für die Ableitung nach der Masse gilt Linear (29). Die inneren Terme kosten in der dortigen Skalierung zusammengenommen höchstens
$$
           \frac C L\sum_{k<n}\sqrt{k+1}=o(\sqrt n),
$$
nach der Geschwisterschranke und Linear (4) mit dem Höhenfaktor, ohne Intervallbeschränkung. Am Blatt ist der lokale Faktor eins. Die Faktoren $L^2/(s'+a)^2$ sind $1+O(u)$ und dürfen mit Gesamtkosten $o(\sqrt n)$ weggelassen werden. Tatsächlich hat ein Blatt nach Linear §§3.2 bis 3.4
$$
                   \mathbb E_{\rm B}[w_{ab}|X_a|]\le C/\sqrt{b+1}.
$$
Dafür genügt die Klasseneinteilung mit $|X_a|\le R_a\sqrt{a+1}$ und dem Vorwärtsüberleben beider Stapel. Dieselbe Schranke gilt für $|U_a(d)|V_b$ nach (3). Die Blätter mit $a$ oder $b$ unter $\varepsilon n$ kosten also zusammen $O(\sqrt{\varepsilon n}+1)$. Auf den übrigen summiert sich der Fehler in (8) zu $o_\varepsilon(\sqrt n)$. Lasse $\varepsilon\downarrow0$. Mit (3) folgt gleichmäßig für alle betrachteten $d$
$$
 \begin{split}
 -\frac{L^2}{\sigma\sqrt n}\,\partial_{s'}G_n
   &= \frac1{\sqrt n}\sum_{a+b=n}U_a(d)V_b+o(1)\\
   &= 2\sqrt{2/\pi}\,\ell_-^2 W(d)+o(1).                            \tag{11}
 \end{split}
$$

Die Lücke ist bei festem $n$ stetig und stückweise rational mit endlich vielen Teilen. Die ausgeschlossenen Endpunkte und ganzzahligen $d$ haben daher keinen Einfluss auf das Integral. Bei $s'=t$ verschwindet die Lücke. Weil $W(d)\ge1$ für $d>0$, wird beim Integrieren der gleichmäßige additive Fehler relativ vernachlässigbar, selbst wenn $\tau\to0$. Aus
$$
         \int_0^\tau W(d)\,dd
             =\sum_{0\le j<\tau}(\tau-j)h_j=\tau W D_p(\tau)
$$
erhält man mit (4)
$$
           \frac{tG_n}{\sigma}
             =\lambda_n C_p'(0+)D_p(\tau)(1+o(1)).
$$
Das ist (1) für $\lambda_n\to0$. Jede Folge hat eine Teilfolge, auf der $\lambda_n$ in $[0,\infty]$ konvergiert. Dasselbe Argument für jede Teilfolge liefert die Behauptung ohne weitere Grenzwertannahme.

Im symmetrischen Beispiel gilt $H_+=1$, und $H_-$ ist mit gleicher Wahrscheinlichkeit null oder eins. In der Reihe für $C_p$ hat jede ganzzahlige Höhe im Mittel zwei Besuche, woraus $C_p(z)=z$ folgt. Die Rückkehrwahrscheinlichkeiten $h_{2j}$ folgen durch Spiegelung bis zum ersten Besuch von $-1$ aus der Differenz $\binom{2j}{j}-\binom{2j}{j-1}$. Damit sind auch die Beispiele aus §1 bewiesen. $\square$
