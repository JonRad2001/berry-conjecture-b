# Die exakte Grenzformel bei endlich vielen Zügen

Für Jonathan Radeck durch OpenAI Codex. Stand 30.12.2026. **Eigenständiger Papierbeweis.** Hier werden nur die Austauschgleichung, endliche Summen und elementare Analysis benutzt. Der lineare Satz für wachsende Zugzahlen wird nicht benötigt. Der Ausgangspunkt sind Rishi Popawalas [Schritt 25 und insbesondere sein Abschnitt über die Schärfe](https://github.com/Rishi0507/berry-bandit-conjecture-1972/blob/aa2359eb77098d6e927df427e6f201503f664d49/PROOF.md). Seine untere Schranke ist der erste Summand der folgenden Gleichung.

## 1. Aussage und Beispiele

Betrachtet werden zwei unabhängige Bernoulli-Arme mit positiven Beta-Prioren desselben Mittels $0<p<1$ und der Konzentrationen $s<t$. Der Vorteil bei einer vorgeschriebenen ersten Wahl des ersten gegenüber dem zweiten Arm bei optimaler Fortsetzung sei $G_n(s,t)$ für **insgesamt $n+1$ Züge**. Es sei $\tau=t-s>0$.

Für die folgenden Konstanten benutze unabhängige Bernoulli-Versuche $\xi_i$ zum festen Parameter $p$ und die **nicht durch die Standardabweichung geteilte** Summe $X_j=\sum_{i=1}^j(\xi_i-p)$. Es sei $X_0=0$ und $T=\inf\{i\ge1:X_i\le0\}$. Definiere
$$
 \begin{split}
 v_b&=\Pr(T>b),\qquad M_a=\mathbb E[X_a\,;T>a],\\
 h_j&=\Pr(X_1\ge0,\ldots,X_j\ge0,\ X_j=0),\qquad h_0=1,\\
 \kappa_{m+1}&=\sum_{a+b=m}M_a v_b .
 \end{split}
$$

**Satz.** Für feste $n\ge1$ und $p$ gilt bei $t\to\infty$ und $\tau=o(t)$ gleichmäßig in der Nähe $\tau/t=0$
$$
 \boxed{\quad
 \frac{G_n(t-\tau,t)}{1/(t-\tau)-1/t}
     =\sum_{j=0}^{n-1}h_j(1-j/\tau)_+\kappa_{n+1-j}
       +O_{n}(1/t).
 \quad}                                                               \tag{1}
$$
Gemeint sind eine nur von $n$ abhängige Konstante $C>0$ und zwei von $n,p$ abhängige Zahlen $c>0,t_0>0$ mit einer Fehlergrenze $C/t$ für $t\ge t_0,\ 0<\tau\le ct$. Insbesondere ist keine Mindestdistanz der beiden Konzentrationen erforderlich.

Bei irrationalem $p$ bleibt allein $\kappa_{n+1}$. Bei rationalem $p$ mit gekürztem Nenner $q$ gibt es einen positiven Zusatz genau bei $\tau>q$ und $n-1\ge q$. Denn bei $j=q$ liefern zunächst die nötigen Erfolge und danach die übrigen Misserfolge ein Wort positiver Wahrscheinlichkeit mit nichtnegativen Präfixen und Endwert null. Für $p=1/2$ und vier Züge ergibt sich beispielsweise
$$
             \frac7{16}+\frac1{16}(1-2/\tau)_+ .
$$
Die Werte für $\tau=1,2,3,50$ sind $7/16,7/16,11/24,199/400$. Damit werden auch die in Schritt 25 beobachteten Abstufungen erklärt.

Die Zahl $\kappa_{m+1}$ stimmt mit dem Koeffizienten von Popawala überein. In der dortigen Darstellung setze $T'=\min(\tilde T,m+1)$ für eine unabhängige Kopie $\tilde T$ von $T$. Durch Stoppen nach höchstens $a$ Schritten ist $M_a=\mathbb E[-X_T\,;T\le a]$. Daher
$$
 \kappa_{m+1}
  =\mathbb E\big[(-X_T)\min(T',m+1-T)\,;T\le m\big].
$$
Das ist der dortige Ausdruck mit $H(m+1)-H(T)$, denn für $T\le m$ gilt $T'-(T+T'-(m+1))_+=\min(T',m+1-T)$. Popawala zählt eine erste Null beim vorletzten Zug als Verbleib bis zum Schluss. Beim ersten Stapel verschwindet dann der Beitrag wegen $-X_T=0$. Beim zweiten ändert sich das Minimum nicht, weil $m+1-T\le m$. Insbesondere ist $\kappa_1=0$ und
$$
             \kappa_{m+2}-\kappa_{m+1}\ge p(1-p)v_m>0 .
$$
Hierfür verwende $M_{a+1}\ge M_a$ und $M_1=p(1-p)$ im Summenausdruck. Somit gilt bei festem $p,n$ und hinreichend großem $t$ mit genügend kleinem $\tau/t$ sogar
$$
                   G_{n+1}(s,t)>G_n(s,t)>0.
$$
Die Größe der dafür nötigen Konzentration darf von $n$ abhängen.

## 2. Die Gleichung und ihre Ableitung

Schreibe $G$ auch für die Lücke an einem beliebigen Paar von Posterioren im Entscheidungsbaum. Am Blatt ist sie die Differenz der aktuellen Mittel. Bei mindestens zwei verbleibenden Zügen gilt Berrys Austauschgleichung
$$
        G=P_A[G']^+ + P_B[G']^-,\qquad
                  [z]^+=\max(z,0),\quad [z]^-=\min(z,0).
$$
Der Strich steht für den Zustand nach dem betreffenden Zug. Zum Beweis ziehe von beiden Startwerten den Wert ab, der zunächst je einen Zug pro Arm und danach die optimale Fortsetzung vorschreibt. Die beiden ersten Züge vertauschen, und der nach dem ersten Zug zusätzlich verfügbare Vorteil ist jeweils der positive Teil der entsprechenden Lücke mit passender Orientierung.

Bei festem $t$ schreibe $s'=t-d$ mit $0<d\le\tau$ und differenziere nach $s'$. An einem Punkt mit $i$ Beobachtungen des ersten und $j$ des zweiten Arms lauten die Mittel
$$
             p_A=p+\frac{X_i}{s'+i},\qquad p_B=p+\frac{Y_j}{t+j},
$$
wobei $X_i,Y_j$ die beiden zentrierten Präfixsummen sind. In der Entscheidungsrechnung stammen die Stapel nun aus den jeweiligen **Beta-Mischungen**. Die beiden Stapel sind unabhängig voneinander. Jeder Wert als Funktion von $s'$ ist stetig und stückweise rational mit endlich vielen Teilen. Auf einem offenen Intervall ohne Entscheidungswechsel wähle $\pi_{ij}=1$ bei $G>0$ und sonst $\pi_{ij}=0$, auch bei einer identisch verschwindenden Lücke. Setze $w_{00}=1$ und
$$
 w_{ij}=\pi_{ij}w_{i-1,j}+(1-\pi_{ij})w_{i,j-1}
                           \qquad(i+j\ge1)
$$
mit Gewicht null an fehlenden Vorgängern. Die Gewichte sind null oder eins. Es gilt
$$
 -(s')^2\partial_{s'}G_n
    =\mathbb E\sum_{i+j\le n}w_{ij}\frac{(s')^2}{(s'+i)^2}X_i\,c_{ij},   \tag{2}
$$
wobei $c_{ij}=1$ am Blatt und sonst $c_{ij}=[G'_{\rm Erfolg\,A}]^+-[G'_{\rm Misserfolg\,A}]^+$ ist. Tatsächlich erzeugt Ableiten von $p_A$ genau den lokalen Summanden. Die fortgesetzten Ableitungen erhalten auf den beiden möglichen Eingängen zum Kind die Faktoren $\pi$ bzw. $1-\pi$. Die Beobachtungswahrscheinlichkeiten sind durch die Erwartung über vollständige Stapel schon berücksichtigt. Jede Änderung der Reihenfolge der beiden Präfixe führt zu demselben Punkt, wodurch die beiden Eingänge die angegebene Rekursion ergeben. Dies beweist (2) durch endliches Ausrollen.

Wir nehmen stets $t$ hinreichend groß und $d/t$ hinreichend klein. Für den festen Baum sind die Mittel überall $p+O_n(1/t)$. Somit sind die Lücken nach endlicher Induktion $O_n(1/t)$, ebenso die inneren $c_{ij}$. Am Blatt weicht $(s')^2/(s'+i)^2$ von eins um $O_n(1/t)$ für $s'\ge t/2$ ab. Die echte Wortverteilung kann für die beschränkten Blattterme mit Fehler $O_n(1/t)$ durch die unabhängigen Versuche vom Mittel $p$ ersetzt werden, da sich jede einzelne bedingte Wahrscheinlichkeit um $O_n(1/t)$ ändert. Die Funktionen $w$ bleiben dabei dieselben. Es folgt
$$
      -(s')^2\partial_{s'}G_n
        =\sum_{a+b=n}\mathbb E_0[w_{ab}X_a]+O_n(1/t).             \tag{3}
$$

## 3. Welche Blätter zählen

Wir beweisen (1) durch Induktion nach $n$. Insbesondere steht bei kleineren positiven Indizes der strikte Vorteil bei gleichen Mitteln und verschiedenen großen, relativ nahen Konzentrationen zur Verfügung, weil der führende Term mindestens $\kappa_2=p(1-p)>0$ beträgt. Für $n=1$ wird der Induktionsschluss ohne diese Voraussetzung geführt. Wir lassen die endlich vielen ganzzahligen $d$ im Ableitungsargument aus.

Bei $X_i\ne Y_j$ hat die Lücke das Vorzeichen von $X_i-Y_j$, sofern $t$ groß und $d/t$ klein genug ist. Denn für den homogenen Schritt $\xi-p$ definiere
$$
   f_0(z)=z,\qquad
   f_{h+1}(z)=\mathbb E[f_h(z+\xi-p)]^+
                   +\mathbb E[f_h(z-(\xi-p))]^-.
$$
Diese Funktionen sind ungerade und streng wachsend. Für $z\ge0$ wächst der Summand beim Erfolg im ersten Teil strikt, alle übrigen sind nicht fallend. Auf der negativen Seite hilft die Symmetrie. Nach endlicher Induktion gilt an jedem Punkt $tG=f_{n-i-j}(X_i-Y_j)+O_n((1+d)/t)$. Am Blatt ist dies die Mittelwertformel. Im Induktionsschritt benutzt man nur die Lipschitzstetigkeit der beiden Abschneidungen und die schon abgeschätzten Wahrscheinlichkeiten. Bei festem $p,n$ gibt es nur endlich viele auftretende Werte. Jeder von null verschiedene Grenzwert hat daher einen festen positiven Abstand von null im Betrag.

Definiere $\mathcal A_a(d)$ durch $X_i\ge0$ für alle $1\le i\le a$ und $X_i>0$ für $d\le i\le a,\ i\ge1$. Definiere $\mathcal B_b$ durch $Y_j>0$ für $1\le j\le b$. Am Blatt gilt
$$
                 w_{ab}X_a=\mathbf1_{\mathcal A_a(d)}
                                  \mathbf1_{\mathcal B_b}X_a.        \tag{4}
$$
Wir können $X_a\ne0$ annehmen. Bei Erfüllung beider Bedingungen sind die Gewichte auf den beiden Achsen bis zu diesem Punkt eins. Positive frühe Höhen erzwingen dies durch den homogenen Vergleich. An einer Null auf der ersten Achse gilt $i<d$, also $s'+i<t$. Sie liegt vor dem Blatt und hat positives Vorzeichen durch die Induktionsannahme. Im gesamten Rechteck folgt dann Gewicht eins, unabhängig von den inneren Entscheidungen.

Umgekehrt gibt es zu einem Blatt mit Gewicht eins einen Weg aus ausgewählten Vorgängern. Angenommen, eine der Bedingungen wird erstmals verletzt. Bei einem ersten Schritt ist $X_i\le0,\ Y_j\ge0$. Ist eine Ungleichung strikt, müsste der zweite Schritt ausgewählt worden sein. Sind beide Werte null, ist $j=0$ und $i>d$, also $s'+i>t$. Die Induktionsannahme nach Vertauschen der Arme schließt den ersten Schritt aus. Bei einem zweiten Schritt ist $Y_j\le0,\ X_i\ge0$. Eine strikte Ungleichung schließt den zweiten Schritt aus. Bei beiden Werten null gilt $i=0$ oder $i<d$, also $s'+i<t+j$. Die Induktionsannahme schließt auch hier den zweiten Schritt aus. Beide Nullfälle liegen wegen $X_a\ne0$ vor dem Blatt. Alle neuen Konzentrationsabstände sind höchstens $d+n$, die größeren Konzentrationen mindestens $t-d$. Für die endlich vielen verwendeten kürzeren Horizonte können wir die Konstanten des Satzes daher vorab passend wählen. Dies beweist (4).

## 4. Abschluss

Zerlege die zulässigen ersten Präfixe nach dem letzten Index mit $X_j=0$. Der Teil danach ist strikt positiv. Damit ist
$$
 \sum_{a+b=n}\mathbb E_0[w_{ab}X_a]
     =\sum_{a+b=n}\sum_{0\le j\le a,\ j<d}h_j M_{a-j}v_b
     =\sum_{0\le j<n,\ j<d}h_j\kappa_{n+1-j}.
$$
Die zweite Gleichheit benutzt $M_0=0$. Zusammengenommen mit (3) erhält man auf jedem betrachteten Intervall sogar die gleichmäßige Formel für die Ableitung. Die Eintrittsschwellen der Vorzeichen können von $p$ abhängen, die Fehlerkonstante in (3) nur von $n$. Nun integriere gegen $(t-d)^{-2}$ über $0<d<\tau$ und benutze $G_n(t,t)=0$. Für $0\le j<\tau$ gilt
$$
 \frac{\int_j^\tau (t-d)^{-2}\,dd}{1/(t-\tau)-1/t}
          =\frac{1-j/\tau}{1-j/t}.
$$
Bei $0\le j<n$ und $t>2n$ ist die rechte Seite $1-j/\tau+O_n(1/t)$. Für $j\ge\tau$ tritt der Summand gar nicht auf. Wegen $0\le h_j\le1$ und $\kappa_{n+1-j}\le(n+1)^2$ folgt (1). Der strikt positive untere Hauptterm schließt die Induktion. $\square$

## 5. Exakte Gleichung vor dem Grenzübergang

Es gibt im selben Bereich sogar eine Form ohne Ableitungen. Für einen einzigen Stapel mit Beta-Prior vom Mittel $p$ und der Konzentration $x$ seien $V_i(x)=\Pr_x(T>i)$, $D_i(x)=\mathbb E_x[X_i\,;T>i]/(x+i)$ und $H_j(x)$ die Wahrscheinlichkeit der bei $h_j$ definierten Rückkehr. Setze
$$
  K_m(x,y)=\sum_{a+b=m}\big(D_a(x)V_b(y)-V_a(x)D_b(y)\big).
$$
Dann gilt bei $s=t-\tau$
$$
           G_n(s,t)=\sum_{\substack{0\le j<n\\ j<\tau}}
                               H_j(s) K_{n-j}(s+j,t).               \tag{5}
$$
In der Tat kann man die Austauschgleichung ohne Ableitung ausrollen. Jede Blattdifferenz $X_a/(s+a)-Y_b/(t+b)$ erhält dasselbe Gewicht wie in (2). In (4) darf man $X_a$ auf beiden Seiten durch diese Differenz ersetzen. Sind beide Endhöhen null, ist die Differenz null. Sonst liegen alle Fälle mit zwei Nullhöhen im Beweis von (4) strikt vor dem Blatt. Die Zerlegung nach der letzten Null des ersten Stapels setzt dessen Mittel auf $p$ zurück, seine Masse ist dann $s+j$. Der verbleibende erste und der zweite Stapel haben die beiden strikten Präfixbedingungen. Ausmultiplizieren ergibt (5). Bei ganzzahligem $\tau$ folgt die Identität durch Stetigkeit, denn $K_{n-j}(t,t)=0$.

Die rechte Seite von (5) hat bei festem $n$ nur eindimensionale Wegsummen. In den reziproken Konzentrationen $u=1/x,v=1/y$ ist $K_m$ nahe null analytisch und antisymmetrisch. Denn die Übergangswahrscheinlichkeit nach $i$ Schritten ist $p+X_i u/(1+iu)$ und entsprechend für $v$. Der erste lineare Term ist $(u-v)\kappa_{m+1}$. Die Antisymmetrie erlaubt es, auch aus dem Rest $u-v$ auszuklammern, indem man seine erste Ableitung ab der Diagonalen integriert. Die verbleibende Schranke ist $O_n(u+v)$, da alle beteiligten zweiten Ableitungen nahe null nur durch $n$ beschränkt sind. Mit $H_j(s)=h_j+O_n(1/t)$ erhält man erneut (1). Die Ableitungsrechnung zeigt zusätzlich das Vorzeichen der Ableitung nach der ersten Masse.

Die exakten Tests in [profil.py](profil.py) vergleichen den Koeffizienten mit einer getrennten Entwicklung der optimalen Gesamtwerte in der Bellman-Rekursion. An Gleichständen erfolgt die Entscheidung in dieser Entwicklung lexikographisch nach den beiden ersten Koeffizienten.
